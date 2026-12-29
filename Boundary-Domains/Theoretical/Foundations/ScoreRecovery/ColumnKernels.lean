import Theoretical.Inverse.Paths.Products

/-! # Exact image of a data kernel in the orthogonal axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

open Program

theorem Row.kernel_image (p : Row V) {Z : Axes d m} (h : Orthogonal Z)
    {X : Table V m} (hx : Feasible F X) (T : Block ℂ d n) :
    (plane (p.trailCol Z X) * T = T ∧ plane (p.signCol Z) * T = 0) ↔
    ∃ Y : Block ℂ m n, p.value X * Y = 0 ∧ T = p.trailCol Z X * Y := by
  have hi := p.trail_iso h hx
  have hj := p.sign_iso h
  have hr := p.inner X h
  have hs : (Real.sqrt p.ends.card:ℂ)⁻¹ * (Real.sqrt p.path.card:ℂ)⁻¹ ≠ 0 := by
    have ha : 0 < p.ends.card := Finset.card_pos.mpr p.ends_nonempty
    have hb : 0 < p.path.card := Finset.card_pos.mpr p.path_nonempty
    positivity
  constructor
  · rintro ⟨hT,h0⟩
    let Y := (p.trailCol Z X)ᴴ * T
    have he : p.trailCol Z X * Y = T := by
      rw [show Y = (p.trailCol Z X)ᴴ * T from rfl,← Matrix.mul_assoc]
      exact hT
    refine ⟨Y,?_,he.symm⟩
    have h1 := congrArg (fun A => (p.signCol Z)ᴴ * A) h0
    dsimp only [plane] at h1
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hj,Matrix.one_mul,Matrix.mul_zero] at h1
    rw [← he,← Matrix.mul_assoc,hr,Matrix.smul_mul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hs
  rintro ⟨Y,hy,rfl⟩
  unfold plane
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (p.trailCol Z X)ᴴ,hi,Matrix.one_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (p.signCol Z)ᴴ,hr,Matrix.smul_mul,hy,smul_zero,
    Matrix.mul_zero]

end BoundaryDomains.Compiler
