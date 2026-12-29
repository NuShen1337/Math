import Paper.Foundations.Quartic.RationalPrices
import Paper.Inverse.Period.StrictOrders
import Paper.Foundations.GroupGraphs.MainGraph

/-! # The first two rows of the strict-order table -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem rational_orders (a b : ℕ) (p : Test a b 718 → Row (Register b 718))
    (h : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register b 718) n),
      (p j).value X = eval X (mainTests a b j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d, optimum F H.Adj d 0 = optimum F (globalEdge p) d 0) :
    (strict .rational H.Adj = (globalQuota p:ℝ)-1 ∧
      ∀ d, 0 < d → (optimum .rational H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 44 ∣ d)) ∧
    (strict .gaussian H.Adj = (globalQuota p:ℝ)-1 ∧
      ∀ d, 0 < d → (optimum .gaussian H.Adj d 0 = (globalQuota p:ℝ)-1 ↔ 22 ∣ d)) := by
  have hq : Coeff.rational = .rational ∨ Coeff.rational = .gaussian := Or.inl rfl
  have hg : Coeff.gaussian = .rational ∨ Coeff.gaussian = .gaussian := Or.inr rfl
  exact ⟨global_order_law hq (mainTests a b) h (fun _ => rational_price hq a b) H (he _),
    global_order_law hg (mainTests a b) h (fun _ => rational_price hg a b) H (he _)⟩

theorem main_windows (a b : ℕ) (p : Test a b 718 → Row (Register b 718))
    (h : ∀ j, ∀ {n : ℕ} (X : BoundaryDomains.Table (Register b 718) n),
      (p j).value X = eval X (mainTests a b j)) (H : SimpleGraph (GlobalGraph p))
    (he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge p) d z) :
    ∀ F t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum F H.Adj t) (globalQuota p:ℝ) := by
  apply full_window
  · intro d hd z hz hu
    rw [he]
    exact global_cap _ _ hd hz (hu.trans (by norm_num))
  · intro t ht
    obtain ⟨d,hd,X,hx,hr⟩ := small_residuals a b ht
    obtain ⟨T,hw,hs⟩ := global_threshold p hx hd ht.le
      (fun j => (h j X).symm ▸ (hr j).le)
    refine ⟨11*d,(reaches_iff (by positivity) ht.le).mpr ?_⟩
    rw [he]
    exact hs.ge.trans hw.le_optimum

end BoundaryDomains.RootTable
