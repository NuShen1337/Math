import Theoretical.Hierarchy.Advice.UniformLowerTag

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {A : Type} {s tail : A → List Bool} {n k : A → Nat}
  {b : ∀ a, Builder (n a)} {read : ∀ a, Fin (k a) → Fin (n a + (b a).count)}
  {e : ∀ a, Emission (b a)}

variable {p : ∀ a, UnboundedFormula (Fin (k a))}

private theorem dispatch_literal (hn : Counts s n) (hs : Writes s (fun a => store (b a)))
    (input : Writes s (fun a => encodeFormula (p a) ++ tail a)) (tag : ∀ a, root (p a) = 0) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (p a).lower)) := by
  have lit (a) : ∃ v, p a = .literal v := by
    have := tag a
    cases he : p a <;> rw [he,root] at this <;> try contradiction
    exact ⟨_,rfl⟩
  choose v eq using lit
  have hv : Tests s v := (input.bit (Counts.constant s 2)).same fun a => by rw [eq]; rfl
  have ht : Writes s tail := (input.drop (Counts.constant s 3)).eq fun a => by rw [eq]; rfl
  refine (emit_literal (read := read) hn hs ht v hv).eq fun a => ?_
  rw [eq]
  rfl

private theorem dispatch_input (hs : Writes s (fun a => store (b a)))
    (hw : Writes s (fun a => env (read a))) (input : Writes s (fun a => encodeFormula (p a) ++ tail a))
    (tag : ∀ a, root (p a) = 1) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (p a).lower)) := by
  have inp (a) : ∃ i, p a = .input i := by
    have := tag a
    cases he : p a <;> rw [he,root] at this <;> try contradiction
    exact ⟨_,rfl⟩
  choose i eq using inp
  have h : Writes s (fun a => unary (i a).val ++ tail a) :=
    (input.drop (Counts.constant s 3)).eq fun a => by rw [eq,encodeFormula,List.append_assoc]; rfl
  obtain ⟨hi,ht⟩ := Writes.splitUnary h
  refine (emit_input hs hw ht i hi).eq fun a => ?_
  rw [eq]
  rfl

private theorem dispatch_neg {limit : Nat} (sub : Compiles limit) (hn : Counts s n)
    (hs : Writes s (fun a => store (b a))) (hw : Writes s (fun a => env (read a)))
    (bound : ∀ a, (p a).size ≤ limit+1) (input : Writes s (fun a => encodeFormula (p a) ++ tail a))
    (tag : ∀ a, root (p a) = 2) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (p a).lower)) := by
  have neg (a) : ∃ q, p a = .neg q := by
    have := tag a
    cases he : p a <;> rw [he,root] at this <;> try contradiction
    exact ⟨_,rfl⟩
  choose q eq using neg
  have small (a) : (q a).size ≤ limit := by
    have := bound a
    rw [eq,UnboundedFormula.size] at this
    omega
  have h : Writes s (fun a => encodeFormula (q a) ++ tail a) :=
    (input.drop (Counts.constant s 3)).eq fun a => by rw [eq,encodeFormula,List.append_assoc]; rfl
  refine (emit_neg hn (sub hn hs hw q small h)).eq fun a => ?_
  rw [eq]
  rfl

/-- Compile a formula of bounded size in a single pass over its code.
Variable names and the previous builder can have unbounded lengths. -/
theorem compiles (limit : Nat) : Compiles limit := by
  induction limit with
  | zero =>
    intro A s tail n k b read hn hs hw p bound input
    refine (Writes.fixed s []).eq fun a => ?_
    have := bound a
    cases h : p a <;> rw [h,UnboundedFormula.size] at this <;> omega
  | succ limit sub =>
    intro A s tail n k b read hn hs hw p bound input
    refine split_bound (read_root input) 4 (fun a => by cases p a <;> simp [root]) ?_
    intro B u i hi eq
    have hn' := hn.reindex u
    have hs' := hs.reindex u
    have hw' := hw.reindex u
    have input' := input.reindex u
    have bound' := fun a => bound (u a)
    interval_cases i
    · exact dispatch_literal hn' hs' input' eq
    · exact dispatch_input hs' hw' input' eq
    · exact dispatch_neg sub hn' hs' hw' bound' input' eq
    · exact dispatch_group sub false hn' hs' hw' bound' input' eq
    · exact dispatch_group sub true hn' hs' hw' bound' input' eq

end NPOracle.LocalArithmetization.UniformLower
