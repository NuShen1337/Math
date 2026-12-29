import Theoretical.Foundations.RankObstruction.Integral
import Paper.Foundations.Resources.Stability
import Statement.Foundations.Experiments.Resources

/-! # Releasing one resource while keeping the other fixed -/

noncomputable section
namespace BoundaryDomains

open Filter Topology
open scoped ENat Classical

variable {V : Type*} {d b : ℕ} {P : Table V d} {E : V → V → Prop} {z w : ℝ}

theorem Clears.gaussian (h : Clears b P) (v : V) :
    ∃ U : Block GaussianInt d d, U.map GaussianInt.toComplex = (b:ℂ) • P v := by
  choose a ha using h.2 v
  refine ⟨Matrix.of fun i j => (⟨a i j,0⟩ : GaussianInt),?_⟩
  ext i j
  simp [Matrix.map_apply,GaussianInt.toComplex_def',ha]

variable [Fintype V] {D B : ℕ∞}

theorem Fits.clearing_denominator (hp : Fits .rational E z P) : ∃ b : ℕ, Clears b P := by
  have hq (v : V) (i j : Fin d) : ∃ r : ℚ, P v i j = r := hp.coeff v i j
  choose q h using hq
  let f : V × Fin d × Fin d → ℕ := fun p => (q p.1 p.2.1 p.2.2).den
  let b := ∏ p, f p
  refine ⟨b,Finset.prod_pos (fun p _ => Rat.den_pos _),?_⟩
  intro v i j
  obtain ⟨n,hn⟩ : (q v i j).den ∣ b := Finset.dvd_prod_of_mem f (Finset.mem_univ (v,i,j))
  refine ⟨(q v i j).num * (n:ℤ),?_⟩
  have hh := congrArg (fun t : ℚ => (t:ℂ)) (Rat.mul_den_eq_num (q v i j))
  push_cast at hh
  rw [h,hn]
  push_cast
  rw [← hh]
  ring

/-- A positive-window witness above the exact rational grid incurs the
integer denominator lower bound of Volume I. -/
theorem Clears.lower (hc : Clears b P) (hp : Fits .rational E z P) (hz : 0 < z)
    (hgap : optimum .rational E d 0 < score P) : ⌈1 / z⌉₊ ≤ b := by
  exact Nat.ceil_le.mpr ((div_le_iff₀ hz).mpr (denominator_lower hp hc.1 hgap hc.gaussian))

theorem budgetScores_bdd (E : V → V → Prop) (D B : ℕ∞) (z : ℝ) :
    BddAbove (budgetScores E D B z) := by
  refine ⟨Fintype.card V,?_⟩
  rintro _ (rfl|⟨d,_,_,_,_,Q,_,_,rfl⟩)
  · exact Nat.cast_nonneg _
  · exact score_le Q

theorem budget_nonneg (E : V → V → Prop) (D B : ℕ∞) (z : ℝ) : 0 ≤ budgetValue E D B z := by
  exact le_csSup (budgetScores_bdd E D B z) (Or.inl rfl)

theorem Fits.le_budget (hp : Fits .rational E z P) (hd : 0 < d)
    (hD : (d:ℕ∞) ≤ D) (hB : (b:ℕ∞) ≤ B) (hc : Clears b P) :
    score P ≤ budgetValue E D B z := by
  exact le_csSup (budgetScores_bdd E D B z) (Or.inr ⟨d,hd,hD,b,hB,P,hp,hc,rfl⟩)

theorem budget_le {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ d : ℕ, 0 < d → (d:ℕ∞) ≤ D → ∀ b : ℕ, (b:ℕ∞) ≤ B →
      ∀ P : Table V d, Fits .rational E z P → Clears b P → score P ≤ t) :
    budgetValue E D B z ≤ t := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨d,hd,hD,b,hB,Q,hq,hc,rfl⟩)
  · exact ht
  · exact h _ hd hD _ hB Q hq hc

theorem budget_mono {D' B' : ℕ∞} (E : V → V → Prop)
    (hd : D ≤ D') (hb : B ≤ B') (hz : z ≤ w) :
    budgetValue E D B z ≤ budgetValue E D' B' w := by
  exact budget_le (budget_nonneg _ _ _ _)
    fun _ hn hD _ hB _ hp hc => (hp.widen hz).le_budget hn (hD.trans hd) (hB.trans hb) hc

/-- The cutoff holds even with the dimension cap already removed. -/
theorem budget_exact (E : V → V → Prop) (D : ℕ∞) (B : ℕ)
    (hz : 0 ≤ z) (ht : (B:ℝ)*z < 1) :
    budgetValue E D B z = budgetValue E D B 0 := by
  refine le_antisymm (budget_le (budget_nonneg _ _ _ _) ?_) (budget_mono E le_rfl le_rfl hz)
  intro d hd hD b hb P hp hc
  have h₁ : (b:ℝ)*z < 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp hb)) hz).trans_lt ht
  exact (hp.exact_of_denominator hc.1 h₁ hc.gaussian).le_budget hd hD hb hc

theorem close_budget_window (E : V → V → Prop) (D : ℕ∞) (B : ℕ) :
    Tendsto (budgetValue E D B) (𝓝[>] 0) (𝓝 (budgetValue E D B 0)) := by
  have ht : ∀ᶠ z : ℝ in 𝓝 0, (B:ℝ)*z < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simp : (B:ℝ) * (0:ℝ) < 1))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with z hz h
  exact (budget_exact E D B (le_of_lt hz) h).symm

theorem release_dimension (E : V → V → Prop) (B : ℕ∞) (z : ℝ) :
    Tendsto (fun D : ℕ => budgetValue E D B z) atTop (𝓝 (budgetValue E ⊤ B z)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup
      (show (budgetScores E ⊤ B z).Nonempty from ⟨0,Or.inl rfl⟩) ha
    rcases hs with rfl|⟨d,hd,_,b,hb,P,hp,hc,rfl⟩
    · exact .of_forall fun _ => hs'.trans_le (budget_nonneg _ _ _ _)
    filter_upwards [eventually_ge_atTop d] with D hD
    exact hs'.trans_le (hp.le_budget hd (ENat.natCast_le_natCast.mpr hD) hb hc)
  · exact fun a ha => .of_forall fun _ => (budget_mono E le_top le_rfl le_rfl).trans_lt ha

theorem release_denominator (E : V → V → Prop) (D : ℕ∞) (z : ℝ) :
    Tendsto (fun B : ℕ => budgetValue E D B z) atTop (𝓝 (budgetValue E D ⊤ z)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup
      (show (budgetScores E D ⊤ z).Nonempty from ⟨0,Or.inl rfl⟩) ha
    rcases hs with rfl|⟨d,hd,hD,b,_,P,hp,hc,rfl⟩
    · exact .of_forall fun _ => hs'.trans_le (budget_nonneg _ _ _ _)
    filter_upwards [eventually_ge_atTop b] with B hB
    exact hs'.trans_le (hp.le_budget hd hD (ENat.natCast_le_natCast.mpr hB) hc)
  · exact fun a ha => .of_forall fun _ => (budget_mono E le_rfl le_top le_rfl).trans_lt ha

theorem unlimited_budget (E : V → V → Prop) (hz : 0 ≤ z) :
    budgetValue E ⊤ ⊤ z = envelope .rational E z := by
  have h₀ := (score_nonneg _).trans ((fits_zero .rational E 1 hz).le_envelope Nat.one_pos)
  refine le_antisymm (budget_le h₀ fun _ hd _ _ _ _ hp _ => hp.le_envelope hd)
    (envelope_le hz ?_)
  intro d hd P hp
  obtain ⟨b,hb⟩ := hp.clearing_denominator
  exact hp.le_budget hd le_top le_top hb

theorem budget_without_denominator (E : V → V → Prop) {D : ℕ} (hD : 0 < D) (hz : 0 ≤ z) :
    budgetValue E D ⊤ z = capped .rational E D z := by
  have h₀ := (score_nonneg _).trans ((fits_zero .rational E D hz).le_optimum)
  refine le_antisymm (budget_le (h₀.trans (optimum_le_capped _ _ hz hD le_rfl)) ?_)
    (capped_le hD ?_)
  · intro d hd hD b hb P hp _
    exact hp.le_optimum.trans (optimum_le_capped _ _ hz hd (ENat.natCast_le_natCast.mp hD))
  · intro d hd hb
    obtain ⟨P,hp,he⟩ := optimum_attained .rational E d hz
    obtain ⟨b,hc⟩ := hp.clearing_denominator
    exact he.symm.le.trans (hp.le_budget hd (ENat.natCast_le_natCast.mpr hb) le_top hc)

end BoundaryDomains
