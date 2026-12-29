import Theoretical.Bounds.Labels.CenteredBasis
import Theoretical.Bounds.Labels.PairedNorm

/-! # The inner product of every label with every normalized anchor is small -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem ratio_small (hB : 0 < B) (hL : 0 < L) (hu : 0 < u)
    (hh : 2 < (L:ℝ)*u^2) :
    Real.sqrt (((B:ℝ)+1)/B) * (Real.sqrt (2*L))⁻¹ < u := by
  rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hs : ((B:ℝ)+1)/B ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact hs.trans_lt (by linarith)

theorem vertex_tag (hB : 0 < B) (hn : Fintype.card (Coord χ L) = B+1)
    (hL : 0 < L) (hu : 0 < u) (hh : 2 < (L:ℝ)*u^2)
    (i : Coord χ L) (p : Fin χ × Bool) (x : Word L) :
    |⟪vertex B i,tag p x⟫_ℝ| < u := by
  rw [vertex_inner B i (tag_plane p x),hn,Nat.cast_add,Nat.cast_one,tag,
    PiLp.smul_apply,smul_eq_mul,← mul_assoc,abs_mul,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (pattern_abs p x i)).trans_lt
    (ratio_small hB hL hu hh)

end BoundaryDomains.Bounds.Anchor
