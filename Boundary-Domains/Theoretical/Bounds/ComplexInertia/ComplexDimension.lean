import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Theoretical.Bounds.ComplexInertia.PositiveExtension

/-! # Counting complex and real positive directions with the same multiplicities -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap Complex
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable [InnerProductSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
variable {S : Submodule ℝ Z} {A : Z →ₗ[ℝ] Z} {B : Z →ₗ[ℂ] Z}

theorem complex_dimension [FiniteDimensional ℝ Z]
    (hs : ∀ x ∈ S, ∀ y ∈ S, ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ:ℂ))
    (ha : ∀ z, A z ∈ S) (he : ∀ z ∈ S, B z = A z)
    (hb : ∀ w, ∃ x ∈ S, ∃ y ∈ S, B w = x + I • y) :
    finrank ℂ (complexPositive B) = positiveIndex A := by
  let K := positive A
  let L := complexPositive B
  have hi (x : K) : x.val ∈ L := positive_real_le ha he x.property
  let f : K × K →ₗ[ℝ] L := {
    toFun := fun u => ⟨u.1.val + I • u.2.val,L.add_mem (hi _) (L.smul_mem I (hi _))⟩
    map_add' := by
      intro u v
      apply Subtype.ext
      change u.1.val + v.1.val + I • (u.2.val + v.2.val) =
        (u.1.val + I • u.2.val) + (v.1.val + I • v.2.val)
      rw [smul_add]
      abel
    map_smul' := by
      intro c u
      apply Subtype.ext
      change c • u.1.val + I • c • u.2.val = c • (u.1.val + I • u.2.val)
      rw [smul_add,smul_comm I] }
  have hk (x : K) : x.val ∈ S := positive_supported ha x.property
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      obtain ⟨h₁,h₂⟩ := pair_unique hs (hk x.1) (hk x.2) (hk y.1) (hk y.2)
        (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    intro w
    obtain ⟨x,hx,y,hy,hw⟩ := positive_pair hs ha he hb w.property
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext hw.symm⟩
  have hd := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ L,Complex.finrank_real_complex] at hd
  change finrank ℂ L = finrank ℝ K
  omega

end BoundaryDomains.Bounds.Inertia
