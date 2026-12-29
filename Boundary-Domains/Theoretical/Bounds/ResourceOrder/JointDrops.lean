import Theoretical.Bounds.ResourceOrder.JointMinimum

/-! # Efficient cap pairs and finite strict drops -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X : Type*} {A : Experiment X} {q : X → ℕ} {z t : ℝ} {d b : ℕ}

theorem efficient_iff : A.efficient q z t d b ↔
    A.denominator q z t d = b ∧ A.orderAt q z t b = d := by
  constructor
  · rintro ⟨h,m⟩
    refine ⟨le_antisymm (denominator_le.mpr h) ?_,le_antisymm (orderAt_le.mpr h) ?_⟩
    · refine le_iInf fun j => le_iInf fun hj => ?_
      have : b ≤ j := (le_total b j).elim id fun l => (m d j le_rfl l hj).2
      exact_mod_cast this
    · refine le_iInf fun i => le_iInf fun hi => ?_
      have : d ≤ i := (le_total d i).elim id fun l => (m i b l le_rfl hi).1
      exact_mod_cast this
  · rintro ⟨h,k⟩
    refine ⟨denominator_le.mp h.le,fun i j hi hj a => ?_⟩
    have d' := k.ge.trans (orderAt_le.mpr (a.raise le_rfl hj))
    have b' := h.ge.trans (denominator_le.mpr (a.raise hi le_rfl))
    exact ⟨by exact_mod_cast d',by exact_mod_cast b'⟩

theorem drop_iff : A.efficient q z t d b ↔
    A.denominator q z t d = b ∧ A.denominator q z t d < A.denominator q z t (d-1) := by
  constructor
  · intro h
    have he := (efficient_iff.mp h).1
    refine ⟨he,lt_of_not_ge fun hu => ?_⟩
    have hx := denominator_le.mp (hu.trans he.le)
    have hz := (h.2 _ _ (Nat.sub_le d 1) le_rfl hx).1
    have hd := h.1.1
    omega
  · rintro ⟨he,hd⟩
    have h := denominator_le.mp he.le
    refine ⟨h,fun i j hi hj hx => ?_⟩
    have hb := he.ge.trans (denominator_le.mpr (hx.raise hi le_rfl))
    refine ⟨le_of_not_gt fun hl => ?_,by exact_mod_cast hb⟩
    exact hd.not_ge ((denominator_le.mpr (hx.raise (show i ≤ d-1 by omega) hj)).trans he.ge)

theorem drops_finite (A : Experiment X) (q : X → ℕ) (z t : ℝ) :
    {d | A.denominator q z t d < A.denominator q z t (d-1)}.Finite := by
  obtain ⟨m,hm⟩ := ENat.exists_eq_iInf (A.denominator q z t)
  apply (Set.finite_Iic m).subset
  intro d hd
  change d ≤ m
  by_contra! h
  have h₁ := (A.cap_antitone q z t).1 (show m ≤ d-1 by omega)
  exact (show A.denominator q z t d < _ from hd).not_ge
    ((h₁.trans_eq hm).trans (iInf_le _ d))

theorem efficient_finite (A : Experiment X) (q : X → ℕ) (z t : ℝ) :
    {p : ℕ × ℕ | A.efficient q z t p.1 p.2}.Finite := by
  apply ((A.drops_finite q z t).image
    (fun d => (d,(A.denominator q z t d).toNat))).subset
  rintro ⟨d,b⟩ h
  have he := drop_iff.mp h
  exact ⟨d,he.2,by simp [he.1]⟩

end BoundaryDomains.Bounds.Experiment
