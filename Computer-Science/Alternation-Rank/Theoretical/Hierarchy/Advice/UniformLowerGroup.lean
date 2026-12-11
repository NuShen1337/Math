import Theoretical.Hierarchy.Advice.UniformLowerEmit
import Theoretical.Machines.BitOracle.BitPredicates

namespace NPOracle.LocalArithmetization.UniformLower

open BoundedFanInCompiler BitEmit ThresholdEncoding SATQueryCertificate TodaExistential.Timed

variable {A : Type} {s tail : A → List Bool} {n k : A → Nat}
  {b : ∀ a, Builder (n a)} {read : ∀ a, Fin (k a) → Fin (n a + (b a).count)}
  {e : ∀ a, Emission (b a)}

/-- Separate finitely many syntactic cases without fixing the input length. -/
theorem split_bound {f : A → List Bool} {d : A → Nat} (hd : Counts s d) (l : Nat)
    (bound : ∀ a, d a ≤ l)
    (cases : ∀ (B : Type) (u : B → A) (i : Nat), i ≤ l → (∀ b, d (u b) = i) →
      Writes (fun b => s (u b)) (fun b => f (u b))) : Writes s f := by
  induction l generalizing A with
  | zero => exact cases A id 0 le_rfl (fun a => Nat.eq_zero_of_le_zero (bound a))
  | succ l ih =>
    apply Writes.decideCases (hd.equal (Counts.constant s (l+1)))
    · exact cases _ Subtype.val (l+1) le_rfl (fun b => b.property)
    · let u := fun b : {a // ¬d a = l+1} => b.val
      apply ih (d := fun b => d (u b)) (hd.reindex u)
        (fun b => Nat.le_of_lt_succ (lt_of_le_of_ne (bound _) b.property))
      intro B v i hi eq
      exact cases B (fun b => u (v b)) i (Nat.le_succ_of_le hi) eq

def Compiles (limit : Nat) : Prop :=
  ∀ {A : Type} {s tail : A → List Bool} {n k : A → Nat}
    {b : ∀ a, Builder (n a)} {read : ∀ a, Fin (k a) → Fin (n a + (b a).count)},
    Counts s n → Writes s (fun a => store (b a)) → Writes s (fun a => env (read a)) →
    ∀ p : ∀ a, UnboundedFormula (Fin (k a)), (∀ a, (p a).size ≤ limit) →
    Writes s (fun a => encodeFormula (p a) ++ tail a) →
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (p a).lower))

def group {α : Type} (any : Bool) (xs : List (UnboundedFormula α)) :=
  if any then BoolFormula.any (xs.map UnboundedFormula.lower)
  else BoolFormula.all (xs.map UnboundedFormula.lower)

theorem emit_cons {n k : Nat} (any : Bool) (p : UnboundedFormula (Fin k))
    (xs : List (UnboundedFormula (Fin k))) (b : Builder n) (read : Fin k → Fin (n+b.count)) :
    emitFormula b read (group any (p :: xs)) =
      let emitted := emitFormula b read p.lower
      binary any emitted (emitFormula emitted.built (fun i => emitted.readWire (read i)) (group any xs)) := by
  cases any <;> rfl

theorem compile_group {limit : Nat} (sub : Compiles limit) (any : Bool) (len : Nat)
    (hn : Counts s n) (hs : Writes s (fun a => store (b a))) (hw : Writes s (fun a => env (read a)))
    (xs : ∀ a, List (UnboundedFormula (Fin (k a)))) (count : ∀ a, (xs a).length = len)
    (small : ∀ a, ∀ p ∈ xs a, p.size ≤ limit)
    (input : Writes s (fun a => (xs a).flatMap encodeFormula ++ tail a)) :
    Writes s (fun a => packed (tail a) (emitFormula (b a) (read a) (group any (xs a)))) := by
  induction len generalizing b xs with
  | zero =>
    have nil (a) := List.eq_nil_of_length_eq_zero (count a)
    simp only [nil,List.flatMap_nil,List.nil_append] at input ⊢
    cases any
    · exact emit_literal hn hs input _ (Writes.fixed _ [true])
    · exact emit_literal hn hs input _ (Writes.fixed _ [false])
  | succ len ih =>
    have exists_cons (a) : ∃ p ps, xs a = p :: ps := by
      cases eq : xs a with
      | nil => have := count a; rw [eq] at this; contradiction
      | cons p ps => exact ⟨p,ps,rfl⟩
    choose p ps eq using exists_cons
    have first := sub (tail := fun a => (ps a).flatMap encodeFormula ++ tail a)
      hn hs hw p (fun a => small a _ (by rw [eq]; exact List.mem_cons_self))
      (input.eq (fun a => by rw [eq,List.flatMap_cons,List.append_assoc]))
    obtain ⟨rest,hi,store'⟩ := unpack first
    let x := fun a => emitFormula (b a) (read a) (p a).lower
    have next := ih (b := fun a => (x a).built) (read := fun a i => (x a).readWire (read a i))
      store' hw ps (fun a => by simpa only [eq,List.length_cons,Nat.succ.injEq] using count a)
      (fun a q h => small a q (by rw [eq]; exact List.mem_cons_of_mem _ h)) rest
    refine (emit_binary any hn (e := x) hi _ next).eq fun a => ?_
    rw [eq,emit_cons]

end NPOracle.LocalArithmetization.UniformLower
