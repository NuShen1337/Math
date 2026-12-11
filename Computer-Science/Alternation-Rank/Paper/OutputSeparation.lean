import Statement

namespace NPOracle

/-- Any feasible threshold above the score of every wrong output distinguishes
the target. Existence is included to exclude the vacuous response pattern. -/
theorem threshold_separates {T Y : Type} (cert : T → Prop) (value : T → Int)
    (output : T → Y) (y : Y) (badBound cut : Int)
    (hbad : ∀ tau, cert tau → output tau ≠ y → value tau ≤ badBound)
    (hcut : badBound < cut)
    (hfeasible : ∃ tau, cert tau ∧ cut ≤ value tau) :
    UniqueOutputAt cert value output y cut := by
  refine ⟨hfeasible, ?_⟩
  intro tau hcert hscore
  apply Classical.byContradiction
  intro hwrong
  have h := hbad tau hcert hwrong
  omega

theorem threshold_bit {T : Type} {n : Nat} {cert : T → Prop} {value : T → Int}
    {output : T → Transcript n} {y : Transcript n} {cut : Int}
    (h : UniqueOutputAt cert value output y cut) (i : Fin n) (b : Bool) :
    (∃ tau, cert tau ∧ cut ≤ value tau ∧ output tau i = b) ↔ y i = b := by
  constructor
  · rintro ⟨tau, ht, hv, hb⟩
    rw [h.2 tau ht hv] at hb
    exact hb
  · intro hb
    obtain ⟨tau, ht, hv⟩ := h.1
    exact ⟨tau, ht, hv, (congrFun (h.2 tau ht hv) i).trans hb⟩

end NPOracle
