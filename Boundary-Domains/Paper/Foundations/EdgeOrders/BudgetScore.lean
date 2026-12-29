import Paper.Foundations.Resources.Stability

/-! # Elimination of a budget without a strict margin in score -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {E : V → V → Prop} {F : Coeff} {d k b : ℕ} {t z : ℝ}

theorem capped_iff [Fintype V] (F : Coeff) (E : V → V → Prop) (hb : 0 < b)
    (hz : 0 ≤ z) (t : ℝ) :
    cost F E z t ≤ b ↔ t ≤ capped F E b z := by
  rw [cost_le_iff]
  constructor
  · rintro ⟨m,hm,h⟩
    exact ((reaches_iff h.1 hz).mp h).trans (optimum_le_capped _ _ hz h.1 hm)
  intro ht
  obtain ⟨d,hd,hh⟩ := exists_max_image (Icc 1 b) (fun i => optimum F E i z)
    ⟨b,mem_Icc.mpr ⟨hb,le_rfl⟩⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact ⟨d,hu,(reaches_iff hl hz).mpr (ht.trans
    (capped_le hb fun n hn hm => hh n (mem_Icc.mpr ⟨hn,hm⟩)))⟩

end BoundaryDomains.OrderAudit
