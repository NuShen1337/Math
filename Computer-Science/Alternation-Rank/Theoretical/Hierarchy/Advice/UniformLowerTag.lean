import Theoretical.Hierarchy.Advice.UniformLowerGroup

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {A : Type} {s tail : A → List Bool} {n k : A → Nat}
  {b : ∀ a, Builder (n a)} {read : ∀ a, Fin (k a) → Fin (n a + (b a).count)}
  {e : ∀ a, Emission (b a)}

def root {α : Type} : UnboundedFormula α → Nat
  | .literal _ => 0
  | .input _ => 1
  | .neg _ => 2
  | .all _ => 3
  | .any _ => 4

private theorem mux {d f : A → Nat} {p : A → Bool} (hp : Tests s p)
    (hd : Counts s d) (hf : Counts s f) : Counts s (fun a => if p a then d a else f a) :=
  (Writes.branch hp hd hf).eq fun a => by by_cases h : p a <;> simp [h]

variable {p : ∀ a, UnboundedFormula (Fin (k a))}

theorem read_root (input : Writes s (fun a => encodeFormula (p a) ++ tail a)) :
    Counts s (fun a => root (p a)) := by
  have bit := fun i => input.bit (Counts.constant s i)
  have val := Counts.constant s
  refine (mux (bit 0) (mux (bit 2) (val 4) (val 3))
    (mux (bit 1) (mux (bit 2) (val 2) (val 1)) (val 0))).same fun a => ?_
  cases p a <;> rfl

private theorem children_small {α : Type} (xs : List (UnboundedFormula α)) :
    xs.length ≤ (xs.map UnboundedFormula.size).sum ∧
      ∀ p ∈ xs, p.size ≤ (xs.map UnboundedFormula.size).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have pos : 0 < x.size := by cases x <;> simp [UnboundedFormula.size]
    rw [List.length_cons,List.map_cons,List.sum_cons]
    constructor
    · omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact Nat.le_add_right _ _
      · exact (ih.2 p h).trans (Nat.le_add_left _ _)

private theorem group_view {k : Nat} (p : UnboundedFormula (Fin k)) (any : Bool)
    (tag : root p = if any then 4 else 3) :
    ∃ xs : List (UnboundedFormula (Fin k)), p.lower = group any xs ∧
      p.size = 1 + (xs.map UnboundedFormula.size).sum ∧
      encodeFormula p = [true,false,any] ++ unary xs.length ++ xs.flatMap encodeFormula := by
  cases any <;> cases p <;> simp only [root] at tag <;> try contradiction
  all_goals
    rename_i m args
    refine ⟨List.ofFn args,?_,?_,?_⟩ <;>
      simp [UnboundedFormula.lower,UnboundedFormula.size,encodeFormula,group,
        List.ofFn_eq_map,List.flatMap_map,List.map_map,Function.comp_def]

theorem dispatch_group {limit : Nat} (sub : Compiles limit) (any : Bool)
    (hn : Counts s n) (hs : Writes s (fun a => store (b a))) (hw : Writes s (fun a => env (read a)))
    (bound : ∀ a, (p a).size ≤ limit+1) (input : Writes s (fun a => encodeFormula (p a) ++ tail a))
    (tag : ∀ a, root (p a) = if any then 4 else 3) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (p a).lower)) := by
  choose xs hlow hsize hcode using fun a => group_view (p a) any (tag a)
  have data : Writes s (fun a => unary (xs a).length ++ ((xs a).flatMap encodeFormula ++ tail a)) := by
    refine (input.drop (Counts.constant s 3)).eq fun a => ?_
    rw [hcode,List.append_assoc,List.append_assoc]
    rfl
  obtain ⟨len,rest⟩ := Writes.splitUnary data
  have nodes (a) : ((xs a).map UnboundedFormula.size).sum ≤ limit := by
    have := bound a
    rw [hsize] at this
    omega
  apply split_bound len limit (fun a => (children_small _).1.trans (nodes a))
  intro B u i hi eq
  refine (compile_group sub any i (hn.reindex u) (hs.reindex u) (hw.reindex u)
    (fun a => xs (u a)) eq (fun a q hq => ((children_small _).2 q hq).trans (nodes (u a)))
    (rest.reindex u)).eq fun a => ?_
  rw [hlow]

end NPOracle.LocalArithmetization.UniformLower
