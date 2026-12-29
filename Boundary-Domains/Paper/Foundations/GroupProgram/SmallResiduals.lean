import Statement.Foundations.GroupProgram.GroupLists
import Theoretical.Foundations.GroupWitness.RealizeTests
import Paper.Foundations.Groups.VanishingAssignment

/-! # One order and one assignment for every occurrence at a positive tolerance -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem small_residuals (a b : ℕ) (ht : 0 < t) :
    ∃ d, 0 < d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ < t := by
  obtain ⟨d,hd,T,U,V,Z,h,hT,hU,hV,h0,hu,hz,he,hq,_,_⟩ := vanishing_assignment ht
  let X := assignment b 718 (mainWord Order) T U V Z
  let i : Test a b 718 := .inr (.inr (.inr ()))
  have hi : eval X (mainTests a b i) = quartic Z := assigned_five
  have hr : numerator (mainTests a b) 0 X = (eval X (mainTests a b i)).rank := by
    rw [hi]
    have hw := assigned_price a b (show (mainWord Order).length = 718+2 from main_length _)
      h hT hU hV hu Z
    rw [expense,h0,mul_zero,zero_add,wordError,tail_zero,← he,sub_self,rank_zero,
      mul_zero,zero_add] at hw
    exact hw
  exact ⟨d,Nat.pos_of_ne_zero hd.out,X,assignment_feasible b 718 _ hu hz,
    uniform_test_bound _ _ i hr (hi.symm ▸ hq)⟩

end BoundaryDomains.RootTable
