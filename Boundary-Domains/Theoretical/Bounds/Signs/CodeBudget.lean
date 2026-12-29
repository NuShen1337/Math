import Theoretical.Bounds.Signs.CodeLength

/-! # An explicit logarithmic dimension bound and space for the simplex -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

theorem width_positive (n : ℕ) (u : ℝ) : 0 < width n u := by
  unfold width
  omega

theorem dimension_budget (n : ℕ) (hχ : 0 < χ) (hu : 0 < u) (h₁ : u ≤ 1) :
    ∃ B : ℕ, 4*χ*width n u = B+1 ∧ width n u ≤ B ∧ 0 < B ∧
      1/u ≤ (B:ℝ) ∧ (B:ℝ) ≤ (32/u^2)*χ*Real.log (2+n) := by
  let L := width n u
  have hl : 0 < L := width_positive n u
  have hle : 2*L ≤ 4*χ*L := Nat.mul_le_mul_right _ (by omega)
  let B := 4*χ*L-1
  have hb : L ≤ B := by unfold B;omega
  refine ⟨B,by change 4*χ*L = B+1;unfold B;omega,hb,hl.trans_le hb,?_,?_⟩
  · have hh : 2 < (L:ℝ)*u^2 := width_large n hu
    have hs : u^2 ≤ u := by nlinarith
    have hl' : 1 ≤ (L:ℝ)*u := by
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) L)]
    exact ((div_le_iff₀ hu).mpr hl').trans (Nat.cast_le.mpr hb)
  have he : (B:ℝ) ≤ 4*χ*(L:ℝ) := by exact_mod_cast (Nat.sub_le (4*χ*L) 1)
  refine he.trans ((mul_le_mul_of_nonneg_left (width_upper n hu h₁) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end BoundaryDomains.Bounds.Anchor
