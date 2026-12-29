import Theoretical.Foundations.HermitianForms.NormalizedTriangle

/-! # The trace inequality for arbitrary triples of positive definite Hermitian forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix
open scoped ComplexOrder
open RankCost

variable {d : ℕ}

theorem congruence_normalizer {A : Sq d} (hA : A.PosDef) :
    ∃ J : Sq d, IsUnit J ∧ Jᴴ * A * J = 1 := by
  let U : Frame d := hA.1.eigenvectorUnitary
  let a := hA.1.eigenvalues
  let b (k : Fin d) := 1-a k
  have he : resolve U a = A := hA.1.spectral_theorem.symm
  have hb (k : Fin d) : b k < 1 := sub_lt_self _ (hA.eigenvalues_pos k)
  have hh : 1-resolve U b = A := by
    rw [← resolve_one U,resolve_sub,← he]
    simp [b]
  let J := (U : Sq d) * scaling b
  have hJ : Jᴴ*A*J=1 := by
    rw [← hh]
    exact (scale_basis U hb).2
  have h : IsUnit (Jᴴ*A*J) := hJ.symm ▸ isUnit_one
  exact ⟨J,(IsUnit.mul_iff.mp h).2,hJ⟩

theorem transport_ratio {J : Sq d} (hJ : IsUnit J) (A B : Sq d) :
    (Jᴴ*A*J) * (Jᴴ*B*J)⁻¹ = Jᴴ*(A*B⁻¹)*(Jᴴ)⁻¹ := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hJ)]
  simp only [Matrix.mul_assoc]

theorem transport_one {J : Sq d} (hJ : IsUnit J) (A B : Sq d) :
    1-(Jᴴ*A*J)*(Jᴴ*B*J)⁻¹-(Jᴴ*A*J)*(Jᴴ*B*J)⁻¹ =
     Jᴴ*(1-A*B⁻¹-A*B⁻¹)*(Jᴴ)⁻¹ := by
  have h := (isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_conjTranspose J).mpr hJ)
  rw [transport_ratio hJ,mul_sub,mul_sub,sub_mul,sub_mul,Matrix.mul_one,Matrix.mul_nonsing_inv _ h]

theorem trace_similar_pair {J : Sq d} (hJ : IsUnit J) (A B : Sq d) :
    (J*A*J⁻¹*(J*B*J⁻¹)).trace = (A*B).trace := by
  have h := (isUnit_iff_isUnit_det _).mp hJ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ J⁻¹ J,
    Matrix.nonsing_inv_mul _ h,Matrix.mul_one,trace_mul_cycle]
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.one_mul]

theorem energy_congr {J : Sq d} (hJ : IsUnit J) (A B : Sq d) :
    energy (Jᴴ*A*J) (Jᴴ*B*J) = energy A B := by
  unfold energy trSquare
  rw [← sub_mul,← mul_sub,← add_mul,← mul_add,transport_ratio hJ,
    trace_similar_pair ((Matrix.isUnit_conjTranspose _).mpr hJ)]

theorem cross_congr {J : Sq d} (hJ : IsUnit J) (A B C : Sq d) :
    cross (Jᴴ*A*J) (Jᴴ*B*J) (Jᴴ*C*J) = cross A B C := by
  unfold cross center
  rw [← add_mul,← mul_add,← add_mul,← mul_add,transport_one hJ,transport_one hJ,
    trace_similar_pair ((Matrix.isUnit_conjTranspose _).mpr hJ)]

theorem triangle {A B C : Sq d} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    (energy A B + energy B C + energy C A)/23040 ≤
      cross A B C + cross B C A + cross C A B := by
  obtain ⟨J,hJ,h⟩ := congruence_normalizer ((hA.add hB).add hC)
  have hj := mulVec_injective_of_isUnit hJ
  rw [mul_add,mul_add,add_mul,add_mul] at h
  have he := triangle_normalized (hA.conjTranspose_mul_mul_same hj)
    (hB.conjTranspose_mul_mul_same hj) (hC.conjTranspose_mul_mul_same hj) h
  simpa only [energy_congr hJ,cross_congr hJ] using he

theorem trace_to_metric {A B C : Sq d} (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    {delta eta err : ℝ} (hd : 0 ≤ delta) (he : 0 ≤ eta)
    (h : cross A B C + cross B C A + cross C A B ≤
      12*eta + (energy A B + energy B C + energy C A)/46080 + 14*err)
    (hr : err^2 ≤ delta*(energy A B + energy B C + energy C A)) :
    energy A B + energy B C + energy C A ≤ 2^42*(delta+eta) := by
  exact common_metric_bound hd he (triangle hA hB hC) h hr

end BoundaryDomains.Forms
