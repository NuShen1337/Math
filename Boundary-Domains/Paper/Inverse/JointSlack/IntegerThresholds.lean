import Paper.Inverse.JointSlack.Denominator
import Paper.Inverse.Assembly.FullDensity

/-! # Signed targets for the grid, and the sign forced by a cap -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {F : Coeff}
  {d : ℕ} {z ε : ℝ} {q : ℤ}

/-- The integer in the two-tolerance theorem need not be an upper bound. -/
theorem integer_slack (h : Minimum F E z (q : ℝ) d) (he : 0 < ε) :
    ∃ D, Minimum F E z ((q:ℝ)-ε) D ∧ min (1/ε) (d : ℝ) ≤ (D : ℝ) ∧ D ≤ d ∧
      (∀ (C : ℝ) (m : ℕ), Reaches F E z ((q:ℝ)-ε) m → (m : ℝ) ≤ C/ε →
        (D : ℝ) ≤ min (C/ε) (d : ℝ)) ∧ (ε*d ≤ 1 → D = d) := by
  have hh : Minimum F E z ((q:ℝ) / (1:ℕ)) d := by simpa using h
  obtain ⟨D,hD,hl,hu,heq⟩ := rational_tolerance Nat.one_pos hh he
  simp only [Nat.cast_one,div_one,one_mul] at hD hl heq
  refine ⟨D,hD,hl,hu,?_,fun ht => heq (by rwa [mul_comm])⟩
  intro C m hm hc
  exact le_min ((show (D : ℝ) ≤ m by exact_mod_cast hD.lower m hm).trans hc)
    (by exact_mod_cast hu)

/-- Any integer cap is nonnegative, so the natural-number deficit agrees
with the signed shortfall without truncation at every positive order. -/
theorem integer_period (hz : 0 ≤ z) (hq : ∀ d, 0 < d → optimum F E d z ≤ (q:ℝ))
    (ex : ∃ d, Reaches F E z (q:ℝ) d) :
    0 ≤ q ∧
    (∀ d : ℕ, 0 < d → (deficit F E z q.toNat d : ℤ) = q*d - peakRank F E z d) ∧
    ∃ g : ℕ, 0 < g ∧ TailPeriod (deficit F E z q.toNat) g ∧
      (∀ p, TailPeriod (deficit F E z q.toNat) p → g ∣ p) ∧
      (∀ k : ℕ, k ∣ g ↔ ∀ m, Reaches F E z (q:ℝ) m → k ∣ m) ∧
      Tendsto (fun n => (Nat.count (fun i => Reaches F E z (q:ℝ) (i+1)) n : ℝ) / n)
        atTop (𝓝 (1/(g:ℝ))) ∧
      ∃ l : ℕ → ℕ, (∀ j < g, l j = 0 ↔ j = 0) ∧
        ∃ N, ∀ d ≥ N, (Reaches F E z (q:ℝ) d ↔ g ∣ d) ∧
          deficit F E z q.toNat d = l (d%g) ∧
          optimum F E d z = (q : ℝ) - (l (d%g) : ℝ) / d := by
  have ha : 0 ≤ (q:ℝ) := (score_nonneg _).trans ((fits_zero F E 1 hz).le_optimum.trans (hq 1 Nat.one_pos))
  have hb : 0 ≤ q := by exact_mod_cast ha
  have hc : (q.toNat:ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hb
  have hu (d : ℕ) (hd : 0 < d) : optimum F E d z ≤ (q.toNat:ℝ) := hc.symm ▸ hq d hd
  refine ⟨hb,?_,?_⟩
  · intro d hd
    have h := hu d hd
    rw [optimum_eq_peakRank _ _ _ hz] at h
    have hm : peakRank F E z d ≤ q.toNat*d := by
      exact_mod_cast (div_le_iff₀ (show 0 < (d:ℝ) by positivity)).mp h
    rw [deficit,Int.natCast_sub hm,Int.natCast_mul,Int.toNat_of_nonneg hb]
  · have hx : ∃ d, Reaches F E z (q.toNat:ℝ) d := by rwa [hc]
    simpa only [hc] using exact_period hz hu hx

end BoundaryDomains.Joint
