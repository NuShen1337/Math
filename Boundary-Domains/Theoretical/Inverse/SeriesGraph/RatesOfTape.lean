import Statement.Inverse.SeriesGraph.OneSeries
import Theoretical.Inverse.Timetable.PayoutTail

/-! # Passage from the normalized price to the graph weights -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {L : ℕ → Effective.Graph} {T : ℕ → ℕ} {U : SimpleGraph V} {m : ℕ}

theorem weight_equation (p : ℚ) (L : ℕ → Effective.Graph) (T : ℕ → ℕ)
    (χ : Effective.Graph → ℝ) (i : ℕ) :
    paymentWeight (p^2) T L i * χ (L i) =
      payout p T (fun j => χ (L j)/(L j).n) i := by
  unfold payout weightAt ratio paymentWeight
  rw [Rat.cast_pow,div_pow,pow_succ (2:ℝ)]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem series_eq (m : ℕ) (p : ℚ) (L : ℕ → Effective.Graph) (T : ℕ → ℕ)
    (χ : Effective.Graph → ℝ) :
    onSeries m (p^2) T L χ = m-tariff p T (fun j => χ (L j)/(L j).n) := by
  unfold onSeries tariff proceeds
  simp only [weight_equation,Rat.cast_pow]
  ring

theorem weight_tail (h : StrictMono T) (hn : ∀ i, 0 < (L i).n)
    (hp : 0 < (p:ℝ)) (hq : (p:ℝ)<1) (χ : Effective.Graph → ℝ)
    (hc : ∀ i, 0 ≤ χ (L i) ∧ χ (L i) ≤ (L i).n)
    (hkn : k ≤ T n) :
    (∑' j, paymentWeight (p^2) T L (j+n)*χ (L (j+n))) ≤ (1/2:ℝ)^k := by
  have hh : UnitStream (fun j => χ (L j)/(L j).n) := by
    intro i
    have he := hn i
    exact ⟨div_nonneg (hc i).1 (by positivity),(div_le_one (by positivity)).mpr (hc i).2⟩
  simp only [weight_equation]
  exact hh.tail_time h hp hq hkn

end BoundaryDomains.Controller
