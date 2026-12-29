import Theoretical.Inverse.Switches.SwitchInputs
import Theoretical.Foundations.Costs.Spectral

/-! # Opening the limiting switch introduces no extra error or dimension -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

variable {W K : Type} [DecidableEq W] {G : K → Expr W} {t : ℝ}

theorem limited_on (L : J → Expr V) {T : Table W d}
    (ht : 0 ≤ t) (hT : Feasible F T) (hg : ∀ j, ‖eval T (G j)‖ ≤ t) :
    ∃ X : Table (Switched V W) d, Feasible F X ∧
      ∀ j, ‖eval X (limitGate L G j)‖ ≤ t := by
  let X := switchTuple (fun _ : V => (1 : Square d)) (-1) T
  have he : X (.inr none) = -1 := rfl
  have ha : auxiliary X = T := rfl
  refine ⟨X,(feasible_identity _ _).switched_on hT,?_⟩
  rintro (j|⟨_,j|⟨_,i,_⟩⟩)
  · rw [limitGate,Sum.elim_inl,eval_guarded,he,gate_on,sub_self,Matrix.mul_zero,norm_zero]
    exact ht
  · rw [limitGate,Sum.elim_inr,cutList,eval_switched,he,gate_on,Matrix.mul_one,ha]
    exact hg j
  · rw [limitGate,Sum.elim_inr,cutList,eval_cross,he,gate_on,Matrix.mul_one,
      Matrix.one_mul,sub_self,norm_zero]
    exact ht

variable [Fintype J]

theorem price_of_residuals {L : J → Expr V} {X : Table V d} (hx : Feasible F X)
    (h : ∀ j, ‖eval X (L j)‖ ≤ t) : price F L d t = 0 := by
  exact le_antisymm ((price_le _ _ hx).trans (by simp [numerator,fun j => badCount_zero (h j)]))
    (price_nonneg _ _ _ _)

theorem limiting_of_residuals (L : J → Expr V)
    (h : ∀ t : ℝ, 0 < t → ∃ d, 0 < d ∧ ∃ X : Table V d,
      Feasible F X ∧ ∀ j, ‖eval X (L j)‖ ≤ t) :
    limiting F L = 0 := by
  refine le_antisymm (limiting_le fun t ht => ?_)
    ((best_nonneg F L 1).trans (best_le_limiting F L one_pos))
  obtain ⟨d,hd,X,hx,he⟩ := h t ht
  exact (best_le F L t hd).trans_eq (price_of_residuals hx he)

end BoundaryDomains.Program
