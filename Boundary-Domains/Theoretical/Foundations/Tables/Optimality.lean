import Statement.Foundations.Experiments.Model

/-! # Fixed-order attainment and actual witness costs -/

noncomputable section
namespace BoundaryDomains

open scoped Matrix Matrix.Norms.L2Operator Classical ENat

variable {V : Type*} {d b : ℕ} {z w τ σ : ℝ} {F H : Coeff}
  {E : V → V → Prop} {P : Table V d}

theorem Coeff.zero (F : Coeff) : F.admits 0 := by
  cases F with
  | rational => exact ⟨0, by simp⟩
  | gaussian => exact ⟨0, 0, by simp⟩
  | real => rfl
  | complex => trivial

theorem Coeff.one (F : Coeff) : F.admits 1 := by
  cases F with
  | rational => exact ⟨1, by simp⟩
  | gaussian => exact ⟨1, 0, by simp⟩
  | real => rfl
  | complex => trivial

theorem fits_zero (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    Fits F E z (fun _ => (0 : Square d)) where
  proj _ := ⟨by simp, by simp⟩
  coeff _ _ _ := F.zero
  edge _ _ _ := by simpa

theorem Fits.widen (h : Fits F E z P) (hzw : z ≤ w) : Fits F E w P :=
  ⟨h.proj, h.coeff, fun u v e => (h.edge u v e).trans hzw⟩

theorem Fits.extend (h : Fits F E z P) (incl : ∀ x, F.admits x → H.admits x) :
    Fits H E z P :=
  ⟨h.proj, fun v i j => incl _ (h.coeff v i j), h.edge⟩

theorem Fits.strictEdge (h : Fits F E 0 P) {u v : V} (e : E u v) :
    P u * P v = 0 :=
  norm_le_zero_iff.mp (h.edge u v e)

variable [Fintype V]

theorem totalRank_le (P : Table V d) : totalRank P ≤ Fintype.card V * d := by
  calc
    totalRank P ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => by
      simpa using (P v).rank_le_card_width
    _ = _ := by simp

theorem score_nonneg (P : Table V d) : 0 ≤ score P := by
  unfold score
  positivity

theorem score_le (P : Table V d) : score P ≤ Fintype.card V := by
  by_cases hd : d = 0
  · simp [score, hd]
  have hd' : 0 < (d : ℝ) := by positivity
  exact (div_le_iff₀ hd').2 (by exact_mod_cast totalRank_le P)

theorem scores_nonempty (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    (scores F E d z).Nonempty :=
  ⟨_, _, fits_zero F E d hz, rfl⟩

theorem scores_bdd (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) :
    BddAbove (scores F E d z) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨P, _, rfl⟩
  exact score_le P

theorem Fits.le_optimum (h : Fits F E z P) : score P ≤ optimum F E d z :=
  le_csSup (scores_bdd F E d z) (show score P ∈ scores F E d z from ⟨P, h, rfl⟩)

/-- Only the rank alphabet must be finite. The coefficient set may be dense. -/
theorem optimum_attained (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) :
    ∃ P : Table V d, Fits F E z P ∧ score P = optimum F E d z := by
  let R (k : ℕ) := ∃ P : Table V d, Fits F E z P ∧ totalRank P = k
  let m := Fintype.card V * d
  have h0 : R 0 := ⟨_, fits_zero F E d hz, by simp [totalRank]⟩
  obtain ⟨P, hp, hk⟩ := Nat.findGreatest_spec (Nat.zero_le m) h0
  refine ⟨P, hp, le_antisymm hp.le_optimum ?_⟩
  refine csSup_le (scores_nonempty F E d hz) ?_
  rintro _ ⟨T, ht, rfl⟩
  have ht' : totalRank T ≤ totalRank P := by
    rw [hk]
    exact Nat.le_findGreatest (totalRank_le T) (show R (totalRank T) from ⟨T, ht, rfl⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht') (Nat.cast_nonneg d)

theorem reaches_iff (hd : 0 < d) (hz : 0 ≤ z) :
    Reaches F E z τ d ↔ τ ≤ optimum F E d z := by
  constructor
  · rintro ⟨_, P, hp, hτ⟩
    exact hτ.trans hp.le_optimum
  · intro h
    obtain ⟨P, hp, hP⟩ := optimum_attained F E d hz
    exact ⟨hd, P, hp, hP.symm ▸ h⟩

theorem optimum_mono (F : Coeff) (E : V → V → Prop) (d : ℕ) (hz : 0 ≤ z) (h : z ≤ w) :
    optimum F E d z ≤ optimum F E d w := by
  obtain ⟨P, hp, hP⟩ := optimum_attained F E d hz
  exact hP.symm.le.trans (hp.widen h).le_optimum

theorem Reaches.relax (h : Reaches F E z τ d) (hzw : z ≤ w) (hs : σ ≤ τ) :
    Reaches F E w σ d := by
  obtain ⟨hd,P,hp,ht⟩ := h
  exact ⟨hd,P,hp.widen hzw,hs.trans ht⟩

theorem Reaches.cost_le (h : Reaches F E z τ d) : cost F E z τ ≤ d := by
  have ex : ∃ n, Reaches F E z τ n := ⟨d, h⟩
  rw [cost, dite_eq_left ex]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' ex h)

/-- Exact elimination of a finite budget, including the empty feasible set. -/
theorem cost_le_iff : cost F E z τ ≤ b ↔ ∃ d, d ≤ b ∧ Reaches F E z τ d := by
  constructor
  · intro h
    unfold cost at h
    split at h
    · rename_i ex
      exact ⟨Nat.find ex, ENat.natCast_le_natCast.mp h, Nat.find_spec ex⟩
    · simp at h
  · rintro ⟨d, hb, hd⟩
    exact hd.cost_le.trans (ENat.natCast_le_natCast.mpr hb)

theorem cost_eq_top_iff : cost F E z τ = ⊤ ↔ ∀ d, ¬ Reaches F E z τ d := by
  simp [cost, not_exists]

theorem cost_anti (F : Coeff) (E : V → V → Prop) (hzw : z ≤ w) (hs : σ ≤ τ) :
    cost F E w σ ≤ cost F E z τ := by
  unfold cost
  split
  · rename_i h
    split
    · rename_i g
      exact ENat.natCast_le_natCast.mpr (Nat.find_min' h ((Nat.find_spec g).relax hzw hs))
    · exact le_top
  · rename_i h
    split
    · rename_i g
      exact (h ⟨_, (Nat.find_spec g).relax hzw hs⟩).elim
    · exact le_rfl

end BoundaryDomains
