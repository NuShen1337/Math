import Statement.Bounds.Spectra.RealAlgData
import Paper.Bounds.Spectra.TwoReadings

/-! # Field operations and the square roots used in elimination -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Unitary Reduction Factor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical ENat

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n k m d D : ℕ} {t w x τ : ℝ} {H B : Square n}
  {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

open Filter Topology LogPotential

variable {a b : ℂ}

theorem RealAlg.rational (ha : Coeff.rational.admits a) : RealAlg a := by
  obtain ⟨q,rfl⟩ := ha
  exact ⟨Complex.ratCast_im q,by simpa using
    (isIntegral_algebraMap (A := ℂ) (x := q))⟩

theorem RealAlg.conj (ha : RealAlg a) : RealAlg (star a) := by
  have he : star a = a := by
    have h : a.im = 0 := ha.real
    apply Complex.ext <;> simp [h]
  exact he.symm ▸ ha

theorem RealAlg.mul (ha : RealAlg a) (hb : RealAlg b) : RealAlg (a*b) :=
  ⟨Coeff.mul ha.real hb.real,ha.integral.mul hb.integral⟩

theorem RealAlg.sub (ha : RealAlg a) (hb : RealAlg b) : RealAlg (a-b) :=
  ⟨Coeff.sub ha.real hb.real,ha.integral.sub hb.integral⟩

theorem RealAlg.inv (ha : RealAlg a) : RealAlg a⁻¹ :=
  ⟨Coeff.inv ha.real,ha.integral.inv⟩

theorem RealAlg.root (ha : RealAlg a) (hp : 0 ≤ a) :
    ∃ x : ℂ, RealAlg x ∧ star x = x ∧ x*x = a := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hp
  let x := (Real.sqrt a.re : ℂ)
  have hx : x^2 = a := by
    unfold x
    rw [← Complex.ofReal_pow,Real.sq_sqrt hr]
    exact Complex.ext rfl hi
  exact ⟨x,⟨Complex.ofReal_im _,IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hx];exact ha.integral)⟩,by simp [x],by rwa [← sq]⟩

theorem RealAlg.product {A : Block ℂ d m} {B : Block ℂ m k}
    (hA : ∀ i j, RealAlg (A i j)) (hB : ∀ i j, RealAlg (B i j)) (i j) :
    RealAlg ((A*B) i j) := by
  refine ⟨Coeff.product (A := A) (B := B) (fun i j => (hA i j).real)
    (fun i j => (hB i j).real) i j,?_⟩
  rw [Matrix.mul_apply]
  exact IsIntegral.sum _ fun l _ => ((hA i l).mul (hB l j)).integral

theorem stack_algebraic {A : Block ℂ m n} {B : Block ℂ k n}
    (ha : ∀ i j, RealAlg (A i j)) (hb : ∀ i j, RealAlg (B i j)) :
    ∃ Y : Block ℂ (m+k) n, (∀ i j, RealAlg (Y i j)) ∧ Yᴴ*Y = Aᴴ*A+Bᴴ*B := by
  let X : Matrix (Fin m ⊕ Fin k) (Fin n) ℂ := Matrix.of (Sum.elim A B)
  refine ⟨X.submatrix finSumFinEquiv.symm id,?_,?_⟩
  · intro i j
    rw [submatrix_apply]
    cases finSumFinEquiv.symm i
    · exact ha _ _
    · exact hb _ _
  · rw [conjTranspose_submatrix,submatrix_mul_equiv]
    ext i j
    simp [X,Matrix.mul_apply,Fintype.sum_sum_type]
    rfl

end BoundaryDomains.Bounds.Spectral
