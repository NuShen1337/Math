import Theoretical.Inverse.Amplification.MatrixEnergy

/-! # Detecting contractivity and Cauchy bounds with matrix units -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

open Finset Matrix Filter Topology

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {K : Type} [Fintype K]

theorem FiniteFactor.single_energy (F : FiniteFactor τ) (i j : K) (a : R) :
    squareTwo (matrixTrace τ K) (Matrix.single i j a) =
      (Fintype.card K:ℝ)⁻¹ * squareTwo τ a := by
  rw [F.matrix_energy]
  simp [Matrix.single_apply,ite_and,apply_ite (squareTwo τ),
    (F.faithful 0).mpr rfl]

variable [Nonempty K]

theorem FiniteFactor.matrix_entry_ball (F : FiniteFactor τ) {X : Matrix K K R}
    (hb : InBall (matrixTrace τ K) X) (i j : K) : InBall τ (X i j) := by
  intro z
  have h := (F.matrix_entry (X * Matrix.single j j z) i j).trans (hb _)
  rw [Matrix.mul_single_apply_same,F.single_energy] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card K:ℝ)⁻¹)).mp h

theorem FiniteFactor.matrix_entry_cauchy (F : FiniteFactor τ) {X : ℕ → Matrix K K R}
    (hc : TwoCauchy (matrixTrace τ K) X) (i j : K) :
    TwoCauchy τ (fun n => X n i j) := by
  intro ε he
  have hK : 0 < (Fintype.card K:ℝ)⁻¹ := by positivity
  obtain ⟨N,hN⟩ := hc _ (mul_pos hK he)
  refine ⟨N,fun m hm n hn => ?_⟩
  exact (mul_lt_mul_iff_right₀ hK).mp
    ((F.matrix_entry (X m-X n) i j).trans_lt (hN m hm n hn))

end BoundaryDomains.Tracial
