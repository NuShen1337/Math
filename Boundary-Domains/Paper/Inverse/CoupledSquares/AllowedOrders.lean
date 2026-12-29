import Paper.Inverse.CoupledSquares.ModelRows
import Paper.Inverse.CoupledSquares.ReadRows
import Theoretical.Foundations.Tables.Endpoints

/-! # The sharp window law for every order and coefficient field -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem allowed_orders (F : Coeff) (hr : 0 < r) (hd : 0 < d) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) :
    optimum F (graph r).Adj d z ≤ quota r ∧
      (optimum F (graph r).Adj d z = quota r ↔ 4^r ∣ d) := by
  have hc := order_cap F r hd hz (small_tolerance hr hz ht)
  exact ⟨hc,fun he => necessary_order hr hd hz ht he.ge,
    fun he => hc.antisymm ((reaches_iff hd hz).mp (sufficient_order F hd hz he))⟩

theorem orders_iff (F : Coeff) (hr : 0 < r) (hz : 0 ≤ z)
    (ht : (r:ℝ)^2*z ≤ 1/1000000) (d : ℕ) :
    Reaches F (graph r).Adj z (quota r) d ↔ 0 < d ∧ 4^r ∣ d := by
  constructor
  · intro h
    exact ⟨h.1,necessary_order hr h.1 hz ht ((reaches_iff h.1 hz).mp h)⟩
  exact fun ⟨hd,he⟩ => sufficient_order F hd hz he

theorem endpoints (F : Coeff) (r : ℕ) :
    strict F (graph r).Adj = quota r ∧ soft F (graph r).Adj = quota r := by
  obtain ⟨hd,U,hU,he⟩ := model F r (le_refl (0:ℝ))
  have ha : (quota r : ℝ) ≤ strict F (graph r).Adj := he.trans (hU.le_envelope hd)
  have hb := strict_le_soft F (graph r).Adj
  have hc : soft F (graph r).Adj ≤ quota r := by
    refine (soft_le_envelope F _ (show (0:ℝ) < 1/20 by norm_num)).trans ?_
    exact envelope_le (by norm_num) fun _ hd' _ h => h.le_optimum.trans
      (order_cap F r hd' (by norm_num) (by norm_num))
  exact ⟨(hb.trans hc).antisymm ha,hc.antisymm (ha.trans hb)⟩

end BoundaryDomains.Coupled
