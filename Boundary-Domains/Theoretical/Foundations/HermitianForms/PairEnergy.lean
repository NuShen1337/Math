import Theoretical.Foundations.HermitianForms.FormEnergy

/-! # Relative energy in the eigenbasis of the remaining form -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped ComplexOrder ComplexConjugate
open RankCost

variable {d : ℕ}

theorem scaling_star (a : Fin d → ℝ) : (scaling a)ᴴ = scaling a := by
  ext i j
  by_cases h : i = j
  · subst j; simp [scaling]
  · simp [scaling,h,Ne.symm h]

theorem scaling_sq {a : Fin d → ℝ} (ha : ∀ i, a i < 1) :
    scaling a * scaling a = diagonal (fun i => (↑(1/(1-a i)) : ℂ)) := by
  unfold scaling
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [← sq,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr (ha i).le),
    one_div,Complex.ofReal_inv]

theorem scale_basis (U : Frame d) {a : Fin d → ℝ} (ha : ∀ i, a i < 1) :
    let J := (U : Sq d) * scaling a
    J * Jᴴ = resolve U (fun i => 1/(1-a i)) ∧ Jᴴ * (1-resolve U a) * J = 1 := by
  intro J
  have hh : J * Jᴴ = resolve U (fun i => 1/(1-a i)) := by
    unfold J
    rw [conjTranspose_mul,scaling_star,← Matrix.mul_assoc,Matrix.mul_assoc (U : Sq d) (scaling a) (scaling a),
      scaling_sq ha]
    rfl
  have he := (resolve_complement U ha).1
  rw [← hh,← Matrix.mul_assoc] at he
  refine ⟨hh,?_⟩
  rw [Matrix.mul_assoc]
  exact mul_eq_one_comm.mp he

theorem scale_entry {a : Fin d → ℝ} (ha : ∀ i, a i < 1) (X : Sq d) (i j : Fin d) :
    (1-a i)*(1-a j)*Complex.normSq ((scaling a * X * scaling a) i j) =
      Complex.normSq (X i j) := by
  unfold scaling
  rw [mul_diagonal,diagonal_mul]
  have h (i : Fin d) : Complex.normSq (↑(Real.sqrt (1-a i))⁻¹ : ℂ) = (1-a i)⁻¹ := by
    rw [Complex.ofReal_inv,map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (sub_nonneg.mpr (ha i).le)]
  rw [map_mul,map_mul,h,h]
  have hi := sub_ne_zero.mpr (ha i).ne'
  have hj := sub_ne_zero.mpr (ha j).ne'
  field_simp

theorem square_conjugate (J X : Sq d) :
    trSquare (Jᴴ * X * J) = trSquare (X * (J * Jᴴ)) := by
  unfold trSquare
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Jᴴ]
  simp only [Matrix.mul_assoc]

theorem scaled_sum (U : Frame d) {a : Fin d → ℝ} (ha : ∀ i, a i < 1)
    {X : Sq d} (hX : X.IsHermitian) :
    let J := (U : Sq d) * scaling a
    let Y := Jᴴ * X * J
    (∑ i, ∑ j, (1-a i)*(1-a j)*Complex.normSq (Y i j)) = trSquare X := by
  intro J Y
  have hy : Y = scaling a * ((U : Sq d)ᴴ * X * (U : Sq d)) * scaling a := by
    unfold Y J
    simp only [conjTranspose_mul,scaling_star,Matrix.mul_assoc]
  have hh : ((U : Sq d)ᴴ * X * (U : Sq d)).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hX.eq,Matrix.mul_assoc]
  simp only [hy,scale_entry ha]
  rw [← square_norm hh,square_conjugate,frame_back,Matrix.mul_one]

theorem relative_positive {A B J : Sq d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : Jᴴ*(A+B)*J=1) :
    (1+Jᴴ*(B-A)*J).PosSemidef ∧ (1-Jᴴ*(B-A)*J).PosSemidef := by
  constructor
  · rw [← h,← add_mul,← mul_add,show A+B+(B-A)=B+B by abel]
    exact (hB.add hB).conjTranspose_mul_mul_same J
  · rw [← h,← sub_mul,← mul_sub,show A+B-(B-A)=A+A by abel]
    exact (hA.add hA).conjTranspose_mul_mul_same J

theorem pair_energy {A B : Sq d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U : Frame d) {a : Fin d → ℝ} (ha : ∀ i, a i < 1)
    (hs : A+B+resolve U a=1) :
    trSquare ((B-A) * resolve U (fun i => 1/(1-a i))) ≤
      9*trSquare (B-A) + 18*(∑ i, (a i-1/3)^2) := by
  let J := (U : Sq d)*scaling a
  have hJ : Jᴴ * (A+B) * J = 1 := by
    rw [eq_sub_of_add_eq hs]
    exact (scale_basis U ha).2
  obtain ⟨hp,hm⟩ := relative_positive hA hB hJ
  have hx : (B-A).IsHermitian := hB.isHermitian.sub hA.isHermitian
  have hy : (Jᴴ * (B-A) * J).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,Matrix.mul_assoc]
  have hv := weighted_energy hy hp hm a
  have he : J * Jᴴ = resolve U (fun i => 1/(1-a i)) := (scale_basis U ha).1
  rw [square_conjugate,he] at hv
  exact hv.trans_eq (congrArg (fun t => 9*t+18*(∑ i, (a i-1/3)^2)) (scaled_sum U ha hx))

end BoundaryDomains.Forms
