import Theoretical.Foundations.Denominators.CommonBudget
import Paper.Foundations.Resources.Budget

/-! # Volume I, Theorem 9.2. Feasible ranks, fixed order and capped order -/

noncomputable section
namespace BoundaryDomains.GridCost

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d r m n b N : ℕ} {A B : Block ℂ d r} {P Q : Square d}
variable {V : Type*} {E : V → V → Prop} {η z τ : ℝ}

theorem include_rational {T : Table V d} (hp : Fits .rational E z T) : Fits .real E z T := by
  exact hp.extend (by rintro _ ⟨q,rfl⟩; simp [Coeff.admits])

variable [Fintype V] {B₀ D : ℕ}

theorem realize_vector (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1)
    (hb : budget (Fintype.card V) d η ≤ B₀)
    {T : Table V d} (hp : Fits .real E (z-η) T) :
    ∃ Q : Table V d, Fits .rational E z Q ∧ (∃ b ≤ B₀, Clears b Q) ∧
      ∀ v, (Q v).rank = (T v).rank := by
  obtain ⟨b,he,Q,hq,hc,hr,_⟩ := simultaneous_grid hd hη ht hp
  rw [sub_add_cancel] at hq
  exact ⟨Q,hq,⟨b,he.trans hb,hc⟩,hr⟩

theorem fixed_bounds (hd : 0 < d) (hη : 0 < η) (ht : η ≤ 1) (hz : η ≤ z)
    (hb : budget (Fintype.card V) d η ≤ B₀) :
    optimum .real E d (z-η) ≤ fixedOptimum E d B₀ z ∧
      fixedOptimum E d B₀ z ≤ optimum .real E d z := by
  obtain ⟨T,hp,he⟩ := optimum_attained .real E d (sub_nonneg.mpr hz)
  obtain ⟨Q,hq,hc,hr⟩ := realize_vector hd hη ht hb hp
  have hl : optimum .real E d (z-η) ∈ fixedScores E d B₀ z :=
    ⟨Q,hq,hc,(grid_score hr).trans he⟩
  have hu : optimum .real E d z ∈ upperBounds (fixedScores E d B₀ z) := by
    rintro _ ⟨U,hU,_,rfl⟩
    exact (include_rational hU).le_optimum
  exact ⟨le_csSup ⟨_,hu⟩ hl,csSup_le ⟨_,hl⟩ hu⟩

theorem capped_bounds (hD : 0 < D) (hη : 0 < η) (ht : η ≤ 1) (hz : η ≤ z)
    (hb : budget (Fintype.card V) D η ≤ B₀) :
    capped .real E D (z-η) ≤ budgetValue E D B₀ z ∧
      budgetValue E D B₀ z ≤ capped .real E D z := by
  have hz' := hη.le.trans hz
  have h₀ := (score_nonneg _).trans ((fits_zero .real E D hz').le_optimum)
  refine ⟨capped_le hD ?_,budget_le (h₀.trans (optimum_le_capped _ _ hz' hD le_rfl)) ?_⟩
  · intro d hd hm
    obtain ⟨T,hp,he⟩ := optimum_attained .real E d (sub_nonneg.mpr hz)
    obtain ⟨Q,hq,⟨b,he',hc⟩,hr⟩ := realize_vector hd hη ht
      ((budget_mono_order hd hη hm).trans hb) hp
    exact ((grid_score hr).trans he).symm.le.trans
      (hq.le_budget hd (ENat.natCast_le_natCast.mpr hm) (ENat.natCast_le_natCast.mpr he') hc)
  · intro d hd hm b _ T hp _
    exact (include_rational hp).le_optimum.trans
      (optimum_le_capped _ _ hz' hd (ENat.natCast_le_natCast.mp hm))

end BoundaryDomains.GridCost
