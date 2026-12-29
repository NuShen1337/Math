import Theoretical.Inverse.ImaginaryTrace.ChangeOfSign

/-! # The factor of two comes only from renormalizing a corner of size at least one half -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ : Type} {d : ℕ} {ε t : ℚ}

theorem relative_corner {r s p : ℕ} (hd : 0 < d) (hr : d ≤ 2*r) (hs : s ≤ p) :
    (s:ℝ) / r ≤ 2 * ((p:ℝ) / d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (d:ℝ) ≤ 2*r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ hp hd']
  exact (mul_le_mul (Nat.cast_le.mpr hs) hr' hd'.le (by positivity)).trans_eq (by ring)

theorem orient_cost (j : ι) {X : Table ι d} (hd : 0 < d) (hx : Feasible .complex X) :
    ∃ (r : ℕ) (Y : Table ι r), 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧ Feasible .complex Y ∧
      Y j = Complex.I • (1 : Square r) ∧ ∀ f : Expr ι,
        ((eval Y f).rank:ℝ) / r ≤ 2 * (((eval X f).rank:ℝ) / d +
          (occurrences (cornerCost j X) f:ℝ) / d) := by
  obtain ⟨r,Y,hr,hb,hy,hj,h⟩ := orient_table j hx
  refine ⟨r,Y,by omega,hr,hb,hy,hj,fun f => ?_⟩
  simpa only [Nat.cast_add,add_div] using relative_corner hd hb (h f)

theorem exact_center (j : ι) {X : Table ι d} (hd : 0 < d) (hx : Feasible .complex X)
    (hs : X j*X j = -1) (hc : ∀ i, Commute (X j) (X i)) :
    ∃ (r : ℕ) (Y : Table ι r), 0 < r ∧ r ≤ d ∧ d ≤ 2*r ∧ Feasible .complex Y ∧
      Y j = Complex.I • (1 : Square r) ∧ ∀ f : Expr ι,
        ((eval Y f).rank:ℝ) / r ≤ 2 * (((eval X f).rank:ℝ) / d) := by
  have hv (i : ι) : cornerCost j X i = 0 := by
    simp [cornerCost,signDefect,crossingDefect,hs,(hc i).eq]
  have hl (f : Expr ι) : occurrences (cornerCost j X) f = 0 := by
    induction f <;> simp_all only [occurrences,add_zero]
  obtain ⟨r,Y,hr,hu,hb,hy,hj,h⟩ := orient_cost j hd hx
  exact ⟨r,Y,hr,hu,hb,hy,hj,fun f => by simpa [hl] using h f⟩

theorem occurrence_control {b : ι → ℕ} {x : ℝ} (hb : ∀ i, (b i:ℝ) / d ≤ x) (f : Expr ι) :
    (occurrences b f:ℝ) / d ≤ (occurrences (fun _ => 1) f:ℝ) * x := by
  induction f with
  | var i => simpa only [occurrences,Nat.cast_one,one_mul] using hb i
  | const => simp [occurrences]
  | add f g hf hg | mul f g hf hg =>
    simp only [occurrences,Nat.cast_add,add_div,add_mul]
    exact add_le_add hf hg
  | adj _ h => exact h

end BoundaryDomains.Moment
