import Paper.Foundations.FiniteTest.CapQuery
import Theoretical.Foundations.Safe.CapRead
import Paper.Foundations.RealInput.RealOrder
import Theoretical.Foundations.OracleValues.ReadBasic

/-! # A dimension bound gives a rational name for the strict endpoint -/

noncomputable section
namespace BoundaryDomains.Effective

open Filter Topology FiniteTest
open scoped Classical ENat

variable {T : Graph} {X : Oracle} {B : ℕ → ℕ} {E : ℕ → Prop} {j Q : ℕ} {v : ℝ}

theorem cap_accuracy {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : cost .complex T.G.Adj 0 (T.A-t) ≤ d) :
    |(cap (T,d,0) : ℝ) - T.A| ≤ t := by
  obtain ⟨m,hmd,hm⟩ := cost_le_iff.mp h
  have hd := hm.1.trans_le hmd
  have hl := ((reaches_iff hm.1 le_rfl).mp hm).trans (optimum_le_capped _ _ le_rfl hm.1 hmd)
  have hu : capped .complex T.G.Adj d 0 ≤ T.A :=
    capped_le_envelope _ _ le_rfl hd
  rw [cap_eq T hd le_rfl,Rat.cast_zero]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem reads_from_order (hr : RealInput.Ordinary) (hb : Run X B)
    (h : ∀ᶠ j in atTop, cost .complex T.G.Adj 0 (T.A-(1/2:ℝ)^j) ≤ B j) :
    Reads X T.A := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  refine Reads.name.mpr ⟨_,(Run.const T).finite_cap
    (hb.comp (Run.id.nadd (Run.const n))) (Run.const 0) (RealInput.finite_order hr),?_⟩
  intro j
  refine (cap_accuracy (by positivity) (hn (j+n) (by omega))).trans ?_
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end BoundaryDomains.Effective
