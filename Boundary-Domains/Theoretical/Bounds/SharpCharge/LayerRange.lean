import Theoretical.Bounds.SharpCharge.EdgeRange
import Theoretical.Bounds.LayerPrice.ChosenCuts
import Theoretical.Bounds.LayerPrice.PriceSupport

/-! # The sharp two-sided envelope of each inertia charge -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} [Fintype V] {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

theorem rank_cover {n m : ℕ} {A : Block ℂ n m} (ha : Aᴴ*A = 1) : m ≤ n := by
  have hr := (rank_mul_le_right Aᴴ A).trans (rank_le_card_height A)
  simpa [ha] using hr

theorem layer_bounds (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (hi : Uᴴ*U = 1) (hw : ∀ i, (Uᴴ*W i)ᴴ*(Uᴴ*W i) = 1) (p : ℝ) :
    0 ≤ unitCost E U W p ∧
      unitCost E U W p ≤ min ((d:ℝ)-n) (Fintype.card V*n:ℝ) := by
  have hr := fun i => rank_cover (hw i)
  have h₁ : (inertia E U W p:ℝ) + (n:ℝ)^2 ≤ (d:ℝ)^2 := by
    exact_mod_cast source_inertia hi E W p
  have h₂ : (inertia E U W p:ℝ) ≤ (Fintype.card V:ℝ)^2 * (n:ℝ)^2 := by
    have hx := (target_inertia hL hS hr U W p).trans
      (Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1)))
    rw [← sq] at hx
    exact_mod_cast hx
  refine ⟨(price_bounds (U:=U) E W p (rank_cover hi)).1,le_min ?_ ?_⟩
  · unfold unitCost
    exact sub_le_sub (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩) le_rfl
  · rw [unitCost,sub_le_iff_le_add,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith [show (0:ℝ) ≤ Fintype.card V*(n:ℝ)^2 by positivity]

theorem height_bounds (hL : ∀ i, ¬ E i i) (hS : ∀ i j, E i j → E j i)
    (hw : Ortho W) (h : H.PosDef) (hp : 0 < p) (w : ℝ) :
    let c := atLevel E W h (fun i => positive_metric_block h (hw i)) p w
    0 ≤ c ∧ c ≤ min ((d:ℝ)-height h w) (Fintype.card V*height h w:ℝ) := by
  dsimp only [atLevel,costOf]
  rw [height,← spectral_rank h (Real.exp w)]
  apply layer_bounds hL hS (axes_spec (spectral_proj h _)).1
  exact fun i => (chosen_bounds h (hw i) w hp).1

end BoundaryDomains.Bounds.Budget
