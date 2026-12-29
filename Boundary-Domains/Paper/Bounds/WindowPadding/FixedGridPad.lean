import Theoretical.Bounds.WindowPadding.IntegralTail
import Paper.Foundations.Resources.Budget

/-! # Exact-order rational scores dominate every zero-padded witness -/

noncomputable section
namespace BoundaryDomains.Bounds.WindowPadding

open Matrix GridCost
open scoped ENat

variable {V : Type*} {E : V → V → Prop} {z : ℝ} {d m b c B D k r : ℕ}
  {P : Table V m} {Q : Table V r}

variable [Fintype V]

theorem grid_upper (E : V → V → Prop) (d B : ℕ) (z : ℝ) :
    BddAbove (fixedScores E d B z) := by
  refine ⟨Fintype.card V,?_⟩
  rintro _ ⟨T,_,_,rfl⟩
  exact score_le T

theorem grid_nonnegative (E : V → V → Prop) (d : ℕ) (hB : 0 < B) (hz : 0 ≤ z) :
    0 ≤ fixedOptimum E d B z := by
  exact (score_nonneg _).trans (le_csSup (grid_upper E d B z)
    ⟨_,fits_zero .rational E d hz,⟨B,le_rfl,zero_clears _ _ hB⟩,rfl⟩)

theorem grid_below_budget (E : V → V → Prop) (hd : 0 < d) (hB : 0 < B) (hz : 0 ≤ z) :
    fixedOptimum E d B z ≤ budgetValue E d B z := by
  refine csSup_le ⟨_,_,fits_zero .rational E d hz,⟨B,le_rfl,zero_clears _ _ hB⟩,rfl⟩ ?_
  rintro _ ⟨T,ht,⟨b,hb,hc⟩,rfl⟩
  exact ht.le_budget hd le_rfl (ENat.natCast_le_natCast.mpr hb) hc

theorem witness_error (hz : 0 ≤ z) (hp : Fits .rational E z P) (hb : b ≤ B)
    (hc : Clears b P) (hm : 0 < m) (hd : 0 < d) :
    score P - fixedOptimum E d B z ≤ (Fintype.card V:ℝ) * (d%m : ℕ) / d := by
  obtain ⟨T,ht,hc',he⟩ := zero_padded hp hc hz hm hd (Nat.div_add_mod d m)
  have hu : score T ≤ fixedOptimum E d B z :=
    le_csSup (grid_upper E d B z) ⟨T,ht,⟨b,hb,hc'⟩,rfl⟩
  have hcast : (m:ℝ)*((d/m:ℕ):ℝ) + (d%m:ℕ) = d := by exact_mod_cast Nat.div_add_mod d m
  have hrem : 0 ≤ ((d%m : ℕ):ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left (score_le P) hrem,
    congrArg (fun x => x * score P) hcast]

end BoundaryDomains.Bounds.WindowPadding
