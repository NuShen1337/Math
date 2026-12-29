import Theoretical.Bounds.Compression.Variation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The exact frame variation on the whole nonnegative half-line -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {K : Type} [RCLike K] {m a b : ℕ} {s : ℝ}

theorem weight_isUnit (H : Block K m a) (hs : 0 ≤ s) : IsUnit (weight H s).det := by
  have hw : (weight H s).PosDef :=
    PosDef.one.add_posSemidef ((posSemidef_conjTranspose_mul_self H).smul hs)
  exact (isUnit_iff_isUnit_det _).mp hw.isUnit

theorem move_ortho_nonneg {A H : Block K m a} (ha : Aᴴ * A = 1)
    (ho : Aᴴ * H = 0) (hs : 0 ≤ s) : (move A H s)ᴴ * move A H s = 1 := by
  exact move_ortho ha ho hs (weight_isUnit H hs)

theorem move_cross_nonneg {A H : Block K m a} {B J : Block K m b}
    (h₁ : Aᴴ * J = 0) (h₂ : Bᴴ * H = 0) (hs : 0 ≤ s) :
    (move A H s)ᴴ * move B J s = Aᴴ * B + s • variation (Aᴴ * B) H J s := by
  exact move_cross h₁ h₂ hs (weight_isUnit H hs) (weight_isUnit J hs)

theorem exact_variation {V : Type*} {r : V → ℕ} {Y H : Frames K m r}
    (T : Finset (V × V)) (hy : Ortho Y) (ho : ∀ v, (Y v)ᴴ * H v = 0)
    (he : ∀ e ∈ T, (Y e.1)ᴴ * H e.2 = 0 ∧ (Y e.2)ᴴ * H e.1 = 0) (hs : 0 ≤ s) :
    let Z : Frames K m r := fun v => move (Y v) (H v) s
    (∀ v, IsUnit (weight (H v) s).det) ∧ Ortho Z ∧
      ∀ e ∈ T, cross Z e = cross Y e + s • variation (cross Y e) (H e.1) (H e.2) s := by
  exact ⟨fun _ => weight_isUnit _ hs,fun v => move_ortho_nonneg (hy v) (ho v) hs,
    fun e h => move_cross_nonneg (he e h).1 (he e h).2 hs⟩

theorem direction_variation {V : Type*} {d : ℕ} {r : V → ℕ} {Y : Frames K m r}
    (X : Frames K d r) (Q : V → Block K m m) (T : Finset (V × V))
    (hy : Ortho Y) (ho : ∀ v, (Y v)ᴴ * Q v = 0)
    (he : ∀ e ∈ T, (Y e.1)ᴴ * Q e.2 = 0 ∧ (Y e.2)ᴴ * Q e.1 = 0)
    (i : Fin m × Fin d) (hs : 0 ≤ s) :
    let H : Frames K m r := fun v => direction (Q v) (X v) i
    let Z : Frames K m r := fun v => move (Y v) (H v) s
    (∀ v, IsUnit (weight (H v) s).det) ∧ Ortho Z ∧
      ∀ e ∈ T, cross Z e = cross Y e + s • variation (cross Y e) (H e.1) (H e.2) s := by
  exact exact_variation (H := fun v => direction (Q v) (X v) i) T hy
    (fun v => direction_orthogonal (ho v) _ _)
    (fun e h => ⟨direction_orthogonal (he e h).1 _ _,direction_orthogonal (he e h).2 _ _⟩) hs

end BoundaryDomains.Bounds
