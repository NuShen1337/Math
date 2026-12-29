import Paper.Bounds.SerialBounds.OnRight
import Mathlib.Data.EReal.Inv

/-! # Integer inverse costs and witness transport -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {z t a r w s : ℝ} {h : ℝ → ℝ}

theorem integer_inverse (hi : ∀ x, ∃ d : ℕ, A.cost x = d) (z t : ℝ) :
    A.actual z t = (⨅ d : ℕ, ⨅ _ : ∃ x, A.cost x ≤ d ∧ A.error x ≤ z ∧ t ≤ A.score x,
      ((d : ℝ) : EReal)) ∧
    A.closed z t = (⨅ d : ℕ, ⨅ _ : (t : EReal) ≤ A.value d z, ((d : ℝ) : EReal)) := by
  constructor
  · refine le_antisymm (le_iInf fun d => le_iInf fun hw => ?_)
      (le_iInf fun x => le_iInf fun he => le_iInf fun hs => ?_)
    · obtain ⟨x,hc,he,hs⟩ := hw
      exact (A.actual_le_cost he hs).trans (EReal.coe_le_coe_iff.mpr hc)
    · obtain ⟨d,hd⟩ := hi x
      exact iInf_le_of_le d (iInf_le_of_le ⟨x,hd.le,he,hs⟩ (by rw [hd]))
  · refine le_antisymm (le_iInf fun d => le_iInf fun h =>
      iInf_le_of_le (d:ℝ) (iInf_le_of_le h le_rfl)) (le_iInf fun b => le_iInf fun h => ?_)
    have hf : (t:EReal) ≤ A.value ⌊b⌋₊ z := by
      apply (A.value_iff).2
      intro η hη
      obtain ⟨x,hx,he,hs⟩ := (A.value_iff.mp h) η hη
      obtain ⟨d,hd⟩ := hi x
      rw [hd] at hx
      exact ⟨x,hd.le.trans (by exact_mod_cast Nat.le_floor hx),he,hs⟩
    obtain ⟨x,hx,_⟩ := (A.value_iff.mp h) 1 one_pos
    obtain ⟨d,hd⟩ := hi x
    have hb : 0 ≤ b := by rw [hd] at hx; exact le_trans (by positivity) hx
    exact iInf_le_of_le ⌊b⌋₊ (iInf_le_of_le hf (EReal.coe_le_coe_iff.mpr (Nat.floor_le hb)))

theorem no_solution (hw : ¬ ∃ x, A.error x ≤ z ∧ t ≤ A.score x) :
    A.actual z t = ⊤ := by
  exact top_unique (le_iInf fun x => le_iInf fun he => le_iInf fun hs =>
    (hw ⟨x,he,hs⟩).elim)

theorem transfer_minimum (hi : ∀ x, ∃ d : ℕ, A.cost x = d)
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ w ∧ s ≤ B.score y ∧ B.cost y ≤ h (A.cost x))
    (ha : A.actual z t = (a:EReal)) : B.actual w s ≤ (h a:EReal) := by
  obtain ⟨x,he,hs,hc⟩ := A.integer_minimum hi (z:=z) (t:=t) (by
    by_contra hn
    exact EReal.coe_ne_top a (ha.symm.trans (A.no_solution hn)))
  obtain ⟨y,hy,ht,hb⟩ := move x he hs
  rw [EReal.coe_eq_coe_iff.mp (hc.symm.trans ha)] at hb
  exact (B.actual_le_cost hy ht).trans (EReal.coe_le_coe_iff.mpr hb)

theorem transfer_obstruction (hi : ∀ x, ∃ d : ℕ, A.cost x = d)
    (move : ∀ x, A.error x ≤ z → t ≤ A.score x →
      ∃ y, B.error y ≤ w ∧ s ≤ B.score y ∧ B.cost y ≤ h (A.cost x))
    (hm : Monotone h) (hb : (h r:EReal) < B.actual w s) :
    (r:EReal) < A.actual z t := by
  by_cases hw : ∃ x, A.error x ≤ z ∧ t ≤ A.score x
  · obtain ⟨x,_,_,hx⟩ := A.integer_minimum hi hw
    have hh := A.transfer_minimum B hi move hx
    rw [hx,EReal.coe_lt_coe_iff]
    exact lt_of_not_ge fun hu => hb.not_ge (hh.trans (EReal.coe_le_coe_iff.mpr (hm hu)))
  · rw [A.no_solution hw]
    exact EReal.coe_lt_top _

end BoundaryDomains.Bounds.Experiment
