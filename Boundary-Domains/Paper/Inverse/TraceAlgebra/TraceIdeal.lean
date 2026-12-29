import Statement.Inverse.Construction.BoundedData
import Paper.Inverse.Limits.TraceNorm
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # The trace ideal and the operations of the quotient -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

variable {A B : SeqMat}

theorem bounded_norm (A : SeqMat) : ∃ c : ℝ, ∀ n, ‖A.val n‖ ≤ c :=
  A.property

theorem null_zero (ω : Filter ℕ) : null ω 0 := by
  change Tendsto (fun n => hsSquare (0 : Square n)) ω (𝓝 0)
  simp [hsSquare]
  exact tendsto_const_nhds

theorem null.add (ha : null ω A) (hb : null ω B) : null ω (A+B) := by
  unfold null at *
  have h := (ha.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => hs_nonneg _) fun n => hs_sum_le (A.val n) (B.val n)

theorem null.adjoint (ha : null ω A) : null ω (star A) := by
  change Tendsto (fun n => hsSquare (A.val n)ᴴ) ω (𝓝 0)
  simp_rw [hs_adj]
  exact ha

theorem null.left (ha : null ω A) (B : SeqMat) : null ω (B*A) := by
  obtain ⟨c,hc⟩ := bounded_norm B
  unfold null at *
  have h := ha.const_mul (c^2)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => hs_nonneg _) fun n => (hs_left (B.val n) (A.val n)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc n) _) (hs_nonneg _))

theorem null.right (ha : null ω A) (B : SeqMat) : null ω (A*B) := by
  simpa only [star_mul,star_star] using (ha.adjoint.left (star B)).adjoint

def ideal (ω : Filter ℕ) : Ideal SeqMat where
  carrier := {A | null ω A}
  zero_mem' := null_zero ω
  add_mem' := fun ha hb => null.add ha hb
  smul_mem' := fun B _ ha => null.left ha B

instance twoSided (ω : Filter ℕ) : (ideal ω).IsTwoSided :=
  ⟨fun B ha => null.right ha B⟩

abbrev Product (ω : Filter ℕ) := SeqMat ⧸ ideal ω

def quotient (ω : Filter ℕ) : SeqMat →ₐ[ℂ] Product ω :=
  Ideal.Quotient.mkₐ ℂ (ideal ω)

theorem quotient_eq (A B : SeqMat) :
    quotient ω A = quotient ω B ↔ null ω (A-B) := by
  exact Ideal.Quotient.eq

theorem quotient_zero (A : SeqMat) :
    quotient ω A = 0 ↔ null ω A := by
  exact Ideal.Quotient.eq_zero_iff_mem

theorem quotient_out (X : Product ω) : quotient ω (Quotient.out X) = X := by
  exact Ideal.Quotient.mk_out X

theorem quotient_onto (ω : Filter ℕ) : Function.Surjective (quotient ω) := by
  exact fun X => ⟨_,quotient_out X⟩

instance quotientStar (ω : Filter ℕ) : Star (Product ω) where
  star X := quotient ω (star (Quotient.out X))

theorem quotient_star (A : SeqMat) : star (quotient ω A) = quotient ω (star A) := by
  apply (quotient_eq _ _).mpr
  have h := ((quotient_eq _ _).mp (quotient_out (quotient ω A))).adjoint
  rwa [star_sub] at h

instance quotientStarRing (ω : Filter ℕ) : StarRing (Product ω) where
  star_involutive := by
    intro X
    obtain ⟨A,rfl⟩ := quotient_onto ω X
    rw [quotient_star,quotient_star,star_star]
  star_mul := by
    intro X Y
    obtain ⟨A,rfl⟩ := quotient_onto ω X
    obtain ⟨B,rfl⟩ := quotient_onto ω Y
    rw [← map_mul,quotient_star,star_mul,map_mul,quotient_star,quotient_star]
  star_add := by
    intro X Y
    obtain ⟨A,rfl⟩ := quotient_onto ω X
    obtain ⟨B,rfl⟩ := quotient_onto ω Y
    rw [← map_add,quotient_star,star_add,map_add,quotient_star,quotient_star]

def polynomial (X : V → Product ω) : Expr V → Product ω
  | .var v => X v
  | .const q => algebraMap ℂ _ (q:ℂ)
  | .add f g => polynomial X f + polynomial X g
  | .mul f g => polynomial X f * polynomial X g
  | .adj f => star (polynomial X f)

def evaluate (X : V → SeqMat) : Expr V → SeqMat
  | .var v => X v
  | .const q => algebraMap ℂ _ (q:ℂ)
  | .add f g => evaluate X f + evaluate X g
  | .mul f g => evaluate X f * evaluate X g
  | .adj f => star (evaluate X f)

def tau (ω : Ultrafilter ℕ) (X : Product (ω : Filter ℕ)) : ℂ :=
  limUnder (ω : Filter ℕ) fun n => mean ((Quotient.out X).val n)

def Supports (A P : Product ω) : Prop :=
  star P = P ∧ P*P = P ∧ A*P = A ∧
  ∀ B : Product ω, A*B = 0 → P*B = 0

variable [Fintype J]

def traceValues (w : Ultrafilter ℕ) (L : J → Expr V) : Set ℝ :=
  {s | ∃ (X : V → Product w) (P : J → Product w),
    (∀ v, X v ∈ unitary (Product w)) ∧
    (∀ i, Supports (polynomial X (L i)) (P i)) ∧
    ∑ i, (tau w (P i)).re = s}

end BoundaryDomains.Tracial
