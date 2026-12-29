import Theoretical.Foundations.EtrInput.SkipFields
import Statement.Foundations.EtrInput.BinaryEquations

/-! # Six unary coordinates and three binary rational fields -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem advance_list {g : V → Bits} {step : Bits → ℕ → ℕ}
    (h : ∀ p s k, step (p ++ (g k ++ s)) p.length = (p ++ g k).length)
    (p s : Bits) (l : List V) :
    (step (p ++ (l.flatMap g ++ s)))^[l.length] p.length = (p ++ l.flatMap g).length := by
  induction l generalizing p with
  | nil => simp
  | cons k l ih =>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,Function.iterate_succ_apply,
      h,← List.append_assoc,ih,List.append_assoc]

theorem step_key (p s : Bits) (k : Key) :
    (afterUnary (p ++ (keyCode k ++ s)))^[6] p.length = (p ++ keyCode k).length := by
  obtain ⟨x,y,z,a,b,c⟩ := k
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil,keyCode,List.append_assoc] using advance_list after_unary p s [x,y,z,a,b,c]

theorem step_rational (p s : Bits) (q : ℚ) :
    (afterField (p ++ (ratCode q ++ s)))^[3] p.length = (p ++ ratCode q).length := by
  have h (a b : Bits) (n : ℕ) :
      afterField (a ++ (binary n ++ b)) a.length = (a ++ binary n).length := after_field _ _ _
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil,ratCode,List.append_assoc] using
      advance_list h p s [q.num.toNat,(-q.num).toNat,q.den]

end BoundaryDomains.EtrInput
