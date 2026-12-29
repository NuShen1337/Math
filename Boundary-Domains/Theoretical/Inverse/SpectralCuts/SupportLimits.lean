import Theoretical.Inverse.SpectralCuts.CutConvergence
import Theoretical.Inverse.TraceConvergence.ProjectionTrace

/-! # The support projection and the kernel of a positive element -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B : R} {m n : ℕ}

theorem FiniteFactor.support_by_limit (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) {S : R} (h : LimitTwo τ (softCut A) S) :
    IsStarProjection S ∧ A*S = A ∧ ∀ Y, A*Y = 0 → S*Y = 0 := by
  have hs : star S = S := by
    have he (n : ℕ) : star (softCut A n) = softCut A n :=
      (IsSelfAdjoint.of_nonneg (softCut_nonneg ha n)).star_eq
    have hs' := h.adjoint F
    simp only [he] at hs'
    exact F.limit_single hs' h
  have hab : A*S = A := F.limit_single (h.mul_left F A) (F.cut_absorbs hn ha)
  have hk (Y : R) (hy : A*Y = 0) : S*Y = 0 := by
    apply (h.mul_right F Y).eq_of_eventually F
    filter_upwards with n
    rw [← cutInverse_right ha,mul_assoc,hy,mul_zero]
  have hp := hk (S-1) (by rw [mul_sub,hab,mul_one,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at hp
  exact ⟨⟨hp,hs⟩,hab,hk⟩

theorem FiniteFactor.positive_support (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : ∃ S, IsStarProjection S ∧ A*S = A ∧ ∀ Y, A*Y = 0 → S*Y = 0 := by
  obtain ⟨S,_,h⟩ := F.cut_converges hn ha
  exact ⟨S,F.support_by_limit hn ha h⟩

theorem FiniteFactor.high_cuts (F : FiniteFactor τ) (hn : ∀ a, ‖a‖ = leftNorm τ a)
    (ha : 0 ≤ A) : ∃ P : ℕ → R, (∀ n, IsStarProjection (P n)) ∧
      (∀ n, P n * softCut A n = P n) ∧ LimitTwo τ (fun n => A * P n) A := by
  choose P hp ha' hk using fun n => F.positive_support hn (aboveCut_nonneg A n)
  refine ⟨P,hp,fun n => ?_,?_⟩
  · have h := hk n (softCut A n - 1) (by rw [mul_sub,aboveCut_fixed,mul_one,sub_self])
    rwa [mul_sub,mul_one,sub_eq_zero] at h
  · refine squeeze_zero (fun _ => nonneg_length _ _) (fun n => ?_) (F.above_limit hn ha)
    have hb := F.right_ball (F.proj_ball (hp n).one_sub) (aboveCut A n - A)
    rwa [mul_sub,mul_one,sub_mul,ha',sub_sub_sub_cancel_left] at hb

end BoundaryDomains.Tracial
