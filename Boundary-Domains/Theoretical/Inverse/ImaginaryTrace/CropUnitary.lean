import Theoretical.Inverse.ImaginaryTrace.SignAtHalf
import Theoretical.Inverse.Estimates.GaugePolar

/-! # A polar completion costs at most one further copy of the leakage rank -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem cropped_unitary {V : Block ℂ d m} (hv : Vᴴ*V=1) (hx : X ∈ unitary (Square d))
    (h : (X*V-V*(Vᴴ*X*V)).rank ≤ n) :
    ∃ Y : Square m, Y ∈ unitary (Square m) ∧ (X*V-V*Y).rank ≤ 2*n := by
  let A := Vᴴ*X*V
  have he : (X*V)ᴴ * (X*V) = 1 := by
    have he' : Xᴴ*X = 1 := hx.1
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,he',
      Matrix.mul_one,hv]
  have h₁ : Aᴴ*A-1 = -((X*V)ᴴ * (X*V-V*A)) := by
    have ha : (X*V)ᴴ * V = Aᴴ := by
      simp only [A,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [Matrix.mul_sub,he,← Matrix.mul_assoc (X*V)ᴴ,ha,neg_sub]
  have h₂ : (Aᴴ*A-1).rank ≤ n := by
    rw [h₁,rank_minus]
    exact (rank_mul_le_right _ _).trans h
  obtain ⟨Y,B,_,hy⟩ := Gauge.polar_factors A
  have h₃ : (V*(A-Y.val)).rank ≤ n := by
    rw [hy]
    exact (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans
      ((rank_mul_le_right _ _).trans h₂))
  refine ⟨Y,Y.property,?_⟩
  have h₄ := (rows_add (X*V-V*A) (V*(A-Y.val))).trans (Nat.add_le_add h h₃)
  rw [Matrix.mul_sub,sub_add_sub_cancel,← two_mul] at h₄
  exact h₄

theorem phase_unitary (m : ℕ) {z : ℂ} (hz : z = Complex.I ∨ z = -Complex.I) :
    z • (1 : Square m) ∈ unitary (Square m) := by
  rcases hz with rfl|rfl <;> constructor <;>
    simp [star_smul,smul_smul,Complex.I_mul_I]

end BoundaryDomains.Moment
