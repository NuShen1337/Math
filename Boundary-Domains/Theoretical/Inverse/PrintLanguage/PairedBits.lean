import Theoretical.Foundations.Oracle.AtomLogic
import Statement.Inverse.CounterCode.Alphabet

/-! # From effective maps on numbered tuples to ordinary computable functions -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective

theorem compute_two {f : ℕ × ℕ → ℕ} (h : Run Zero f) : Computable f := by
  have hc : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) := Primrec₂.natPair.to_comp
  refine ((Run.codes.mpr h).computable.comp hc).of_eq ?_
  rintro ⟨a,b⟩
  change f ((Nat.pair a b).unpair)=_
  rw [Nat.unpair_pair]

theorem compute_three {f : ℕ × ℕ × ℕ → ℕ} (h : Run Zero f) : Computable f := by
  have hc : Computable (fun z : ℕ × ℕ × ℕ => Nat.pair z.1 (Nat.pair z.2.1 z.2.2)) :=
    Primrec₂.natPair.to_comp.comp .fst (Primrec₂.natPair.to_comp.comp
      (Computable.fst.comp .snd) (Computable.snd.comp .snd))
  refine ((Run.codes.mpr h).computable.comp hc).of_eq ?_
  rintro ⟨a,b,c⟩
  let n := Nat.pair a (Nat.pair b c)
  change f (n.unpair.1,n.unpair.2.unpair)=_
  simp [n]

theorem test_three {p : ℕ × ℕ × ℕ → Prop} [DecidablePred p] (h : Computes Zero p) :
    Computable (fun z => decide (p z)) := by
  apply (Primrec.eq.decide.to_comp.comp (compute_three h.flag_run) (.const 0)).of_eq
  intro z
  by_cases hp : p z <;> simp [Effective.flag,hp]

end BoundaryDomains.Counter
