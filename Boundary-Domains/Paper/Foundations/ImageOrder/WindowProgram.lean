import Paper.Foundations.ImageOrder.OrbitPhase
import Paper.Foundations.GroupProgram.SmallResiduals
import Theoretical.Foundations.ImageOrder.GeometricWindow

/-! # The extension degree and all residuals controlled at a single order -/

noncomputable section
namespace BoundaryDomains.RootTable

open Forms LocalRepair RankCost Matrix Program Short Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem regular_residuals (a b j : ℕ) (hj : 0 < j) (ht : 0 < t)
    (hm : 20*Real.pi/t < (↑(Order^j-1 : ℕ) : ℝ)) :
    ∃ d, 0 < d ∧ RegularOrder j d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d,
      Feasible .complex X ∧ ∀ i, ‖eval X (mainTests a b i)‖ < t/2 := by
  have hmp : 0 < Order^j-1 := by
    exact_mod_cast (show (0:ℝ) < 20*Real.pi/t by positivity).trans hm
  obtain ⟨ξ,hξ,he⟩ := small_scalar _ hmp
  obtain ⟨d,hd,T,U,V,hD,h,hT,hU,hV,h0,hu,hp⟩ := measured_phase j hj ξ hξ
  let Z := ξ.val • (1 : Sq d)
  have hz : Z ∈ unitary (Sq d) := by
    unfold Z
    constructor
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.1,one_smul]
    · rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.2,one_smul]
  have hq : ‖quartic Z‖ < t/2 := by
    rw [show Z = ξ.val • (1 : Sq d) from rfl,scalar_residual]
    exact he.trans_lt (angular_margin ht hm)
  let X := assignment b 718 (mainWord Order) T U V Z
  let i : Test a b 718 := .inr (.inr (.inr ()))
  have hi : eval X (mainTests a b i) = quartic Z := assigned_five
  have hr : numerator (mainTests a b) 0 X = (eval X (mainTests a b i)).rank := by
    rw [hi]
    have hw := assigned_price a b (show (mainWord Order).length = 718+2 from main_length _)
      h hT hU hV hu Z
    rw [expense,h0,mul_zero,zero_add,wordError,tail_zero,hp,
      show Z = ξ.val • (1 : Sq d) from rfl,sub_self,rank_zero,mul_zero,zero_add] at hw
    exact hw
  exact ⟨d,Nat.pos_of_ne_zero hd.out,hD,X,assignment_feasible b 718 _ hu hz,
    uniform_test_bound _ _ i hr (hi.symm ▸ hq)⟩

end BoundaryDomains.RootTable
