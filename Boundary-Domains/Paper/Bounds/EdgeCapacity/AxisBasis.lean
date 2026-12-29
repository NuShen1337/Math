import Paper.Bounds.Calibration.CalibratedRead
import Theoretical.Bounds.Placement.AxisMask

/-! # Extracting a basis from the left column without enlarging the order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Reader
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J L : Type} {d s r : ℕ} {F : Coeff}
  {A B : Block ℂ d s} {P Q U : Square d}

/-- A frame of the full prescribed rank spans the whole projected space. -/
theorem basis_of_fixed (hp : IsProjection P) (hr : P.rank = s)
    (ha : Aᴴ*A = 1) (hf : P*A = A) : plane A = P := by
  obtain ⟨V,-,hp'⟩ := axis_basis hp hr
  have he : V*(Vᴴ*A) = A := by rw [← Matrix.mul_assoc,hp',hf]
  have hu : (Vᴴ*A)ᴴ * (Vᴴ*A) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,he,ha]
  have hw : (Vᴴ*A)*(Vᴴ*A)ᴴ = 1 := mul_eq_one_comm.mp hu
  calc
    plane A = plane (V*(Vᴴ*A)) := by rw [he]
    _ = P := by
      rw [plane,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc V,hw,Matrix.mul_one,hp']

theorem mask_basis (F : Coeff) (hp : coordinate P) (hr : P.rank = s) :
    ∃ B : Block ℂ d s, Entries F B ∧ Bᴴ*B = 1 ∧ plane B = P := by
  obtain ⟨S,rfl⟩ := hp
  have hs : Fintype.card S = s := by rw [Fintype.card_coe,← mask_rank,hr]
  let e := (Fintype.equivFinOfCardEq hs).symm
  let B : Block ℂ d s := Matrix.of fun i j => if i = (e j).val then 1 else 0
  have hb : Bᴴ * B = 1 := by
    ext i j
    simp [B,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  refine ⟨B,?_,hb,basis_of_fixed (mask_proj _) hr hb ?_⟩
  · intro i j
    unfold B
    rw [Matrix.of_apply]
    split <;> first | exact F.one | exact F.zero
  · ext i j
    rw [mask,diagonal_mul]
    by_cases h : i = (e j).val
    · subst i
      simp [(e j).property]
    · simp [B,h]

/-- A signed reader relation preserves the contribution to the column Gram. -/
theorem equal_contribution (hq : IsProjection Q)
    (ho : P*Q = 0) (hu : AxisMap P Q U) (σ : Bool)
    (he : graph P Q U σ * B = 0) :
    Bᴴ * (Q*B) = Bᴴ * (P*B) := by
  have he' := (hu.graph_zero ho σ B).mp he
  calc
    Bᴴ * (Q*B) = (Q*B)ᴴ * (Q*B) := by
      rw [conjTranspose_mul,hq.hermitian,Matrix.mul_assoc,← Matrix.mul_assoc Q,hq.idem]
    _ = Bᴴ * (P*B) := by
      rw [he',conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,conjTranspose_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc (Reader.flip σ U)ᴴ,(hu.flipped σ).source]

/-- Projecting the coordinate basis onto a single output axis and scaling
by the integer square root gives a basis over the original field. -/
theorem scaled_axis_basis (hp : IsProjection P) (hr : P.rank = s)
    (fp : Entries F P) (fb : Entries F B)
    (he : (r:ℂ)^2 • (Bᴴ * (P*B)) = 1) :
    ∃ A : Block ℂ d s, Entries F A ∧ Aᴴ*A=1 ∧ plane A=P := by
  let A := (r:ℂ) • (P*B)
  have ha : Aᴴ*A = 1 := by
    rw [show A = (r:ℂ) • (P*B) from rfl,conjTranspose_smul,star_natCast,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,conjTranspose_mul,hp.hermitian,
      Matrix.mul_assoc,← Matrix.mul_assoc P,hp.idem,he]
  have hfix : P*A = A := by
    simp only [A,Matrix.mul_smul,← Matrix.mul_assoc,hp.idem]
  exact ⟨A,(fp.mul fb).smul (by simpa using F.rational_scalar r),ha,
    basis_of_fixed hp hr ha hfix⟩

end BoundaryDomains.Bounds.Capacity
