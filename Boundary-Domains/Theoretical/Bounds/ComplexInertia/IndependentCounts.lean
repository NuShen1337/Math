import Theoretical.Bounds.ComplexInertia.PairedInner
import Theoretical.Bounds.ComplexInertia.DifferenceExtension

/-! # Independent directed coordinates give the real charge multiplicity -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

open scoped InnerProductSpace
variable [Fintype V]

theorem independent_inertia (hS : ∀ i j, E i j → E j i)
    (U : Block ℂ d n) (W : Frames ℂ d r) (p : ℝ) :
    finrank ℂ (complexPositive (complexDifference (firstMap E U W) (secondMap E U W) p)) =
      inertia E U W p := by
  let S := LinearMap.range (test E W ∘ₗ unpack d)
  apply complex_index (S:=S)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact paired_inner hS (unpack_hermitian x) (unpack_hermitian y) W
  · intro x
    refine ⟨code d (sandwich U (unpack n x)),?_⟩
    simp only [LinearMap.comp_apply,firstMap,
      unpack_code (sandwich_hermitian U (unpack_hermitian x))]
  intro y
  have hy := unpack_hermitian y
  have hh : (unpack d y - sandwich U (compress U (unpack d y)))ᴴ =
      unpack d y - sandwich U (compress U (unpack d y)) := by
    rw [conjTranspose_sub,hy,sandwich_hermitian U (compress_hermitian U hy)]
  refine ⟨code d (unpack d y - sandwich U (compress U (unpack d y))),?_⟩
  simp only [LinearMap.comp_apply,secondMap,LinearMap.sub_apply,LinearMap.id_apply,unpack_code hh]

end BoundaryDomains.Bounds.Budget
