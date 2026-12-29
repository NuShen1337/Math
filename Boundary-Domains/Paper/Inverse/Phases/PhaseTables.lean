import Statement.Inverse.Phases.RealizationData
import Paper.Foundations.GroupProgram.SmallResiduals
import Paper.Foundations.GroupProgram.UnitPrice

/-! # Reading a short-period representation as the original three tables -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

open RankCost Program

variable {d : ℕ} {ξ : unitary ℂ}

theorem Realizes.tables (hx : Realizes Order d ξ) :
    ∃ T U V : RootTable.Table d, Links T U V ∧
      T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Square d) ∧ (U g).val ∈ unitary (Square d) ∧
        (V g).val ∈ unitary (Square d)) ∧ phase T U V = ξ.val • (1 : Square d) := by
  obtain ⟨_,S,hs,hu,h⟩ := hx
  refine ⟨S 1,S 0,S 2,
    ⟨fun x => (hs 0 x).symm,fun x => (hs 2 x).symm,fun x => (hs 1 x).symm⟩,
    map_one _,map_one _,map_one _,?_,fun g => ⟨hu _ _,hu _ _,hu _ _⟩,?_⟩
  · simp only [errorSum,hom_cost,zero_add]
  unfold phase
  rw [← word_val,left_roots S,h]

theorem Realizes.tests (hx : Realizes Order d ξ) (a b : ℕ) :
    ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ ≤ ‖ξ.val^4-ξ.val^3-ξ.val^2-ξ.val+1‖ := by
  have : NeZero d := ⟨hx.1.ne'⟩
  obtain ⟨T,U,V,h,hT,hU,hV,h0,hu,he⟩ := hx.tables
  let Z := ξ.val • (1 : Square d)
  have hz : Z ∈ unitary (Square d) := by
    constructor
    · unfold Z
      rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.1,
        one_smul]
    · unfold Z
      rw [star_smul,star_one,smul_mul_assoc,one_mul,smul_smul,ξ.property.2,one_smul]
  let X := assignment b 718 (mainWord Order) T U V Z
  let i : Test a b 718 := .inr (.inr (.inr ()))
  have hi : eval X (mainTests a b i) = quartic Z := assigned_five
  have hr : numerator (mainTests a b) 0 X = (eval X (mainTests a b i)).rank := by
    rw [hi]
    have hw := assigned_price a b (show (mainWord Order).length = 718+2 from main_length _)
      h hT hU hV hu Z
    rw [expense,h0,mul_zero,zero_add,wordError,tail_zero,he,show Z = ξ.val • 1 from rfl,
      sub_self,rank_zero,mul_zero,zero_add] at hw
    exact hw
  refine ⟨X,assignment_feasible b 718 _ hu hz,fun j => ?_⟩
  by_cases hj : j = i
  · rw [hj,hi]
    exact (scalar_residual _).le
  rw [outside_last _ _ _ hr j hj,norm_zero]
  exact norm_nonneg _

theorem available_assignment (hm : 0 < m) (h : available Order m d) (a b : ℕ) :
    0 < d ∧ ∃ X : BoundaryDomains.Table (Register b 718) d, Feasible .complex X ∧
      ∀ j, ‖eval X (mainTests a b j)‖ ≤ 10*Real.pi/m := by
  obtain ⟨ξ,hξ,he⟩ := small_scalar m hm
  obtain ⟨X,hX,ht⟩ := (h ξ hξ).tests a b
  exact ⟨(h ξ hξ).1,X,hX,fun j => (ht j).trans he⟩

end BoundaryDomains.Phase
