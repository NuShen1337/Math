import Theoretical.Inverse.ImaginaryTrace.ApproximateSign
import Theoretical.Foundations.Reader.AxisBases

/-! # A single sign and a common compression for all variables -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix RankRing Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} {m d n : ℕ} {J P U X : Square d} {A B : Block ℂ d m}

theorem large_sign (hJ : J ∈ unitary (Square d)) :
    ∃ (P : Square d) (z : ℂ), IsProjection P ∧ d ≤ 2 * P.rank ∧
      (z = Complex.I ∨ z = -Complex.I) ∧ (J * P - z • P).rank ≤ (J*J+1).rank ∧
      ∀ X : Square d, (P*X-X*P).rank ≤ (J*X-X*J).rank + 2*(J*J+1).rank := by
  obtain ⟨P,hp,hn,he,hr⟩ := sign_range hJ
  by_cases ht : d ≤ 2 * P.rank
  · exact ⟨P,Complex.I,hp,ht,.inl rfl,hr,sign_commutator he hr⟩
  refine ⟨1-P,-Complex.I,Residual.complement hp,?_,.inr rfl,?_,?_⟩
  · have := Residual.complement_rank hp
    omega
  · rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at hn
    rw [hn,rank_zero]
    exact Nat.zero_le _
  · intro X
    have h : (1-P)*X-X*(1-P) = -(P*X-X*P) := by
      rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
      abel
    rw [h,rank_minus]
    exact sign_commutator he hr X

theorem sign_isometry (hJ : J ∈ unitary (Square d)) :
    ∃ (r : ℕ) (V : Block ℂ d r) (z : ℂ), r ≤ d ∧ d ≤ 2*r ∧ Vᴴ*V = 1 ∧
      (z = Complex.I ∨ z = -Complex.I) ∧
      (J*V-V*(z • (1 : Square r))).rank ≤ (J*J+1).rank ∧
      ∀ X : Square d, (X*V-V*(Vᴴ*X*V)).rank ≤ (J*X-X*J).rank + 2*(J*J+1).rank := by
  obtain ⟨P,z,hp,ht,hz,hr,hc⟩ := large_sign hJ
  obtain ⟨V,hV,hP⟩ := Reader.axis_basis hp rfl
  have hv : P*V = V := by
    have ha := Matrix.mul_assoc V Vᴴ V
    rwa [hP,hV,Matrix.mul_one] at ha
  refine ⟨P.rank,V,z,by simpa using P.rank_le_card_width,ht,hV,hz,?_,?_⟩
  · have hh := (rank_mul_le_left (J*P-z • P) V).trans hr
    rw [Matrix.mul_smul,Matrix.mul_one]
    rwa [Matrix.sub_mul,Matrix.mul_assoc,hv,Matrix.smul_mul,hv] at hh
  · intro X
    have h : X*V-V*(Vᴴ*X*V) = -((P*X-X*P)*V) := by
      rw [Matrix.sub_mul,Matrix.mul_assoc X P,hv,neg_sub,← Matrix.mul_assoc V,
        ← Matrix.mul_assoc V,hP]
    rw [h,rank_minus]
    exact (rank_mul_le_left _ _).trans (hc X)

end BoundaryDomains.Moment
