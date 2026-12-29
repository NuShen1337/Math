import Theoretical.Foundations.Corners.JoinTables
import Theoretical.Foundations.Corners.CornerRead
import Theoretical.Foundations.Coefficients.Density
import Paper.Foundations.Resources.Queries

/-! # A join with a prescribed independent set -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Coeff} {z a : ℝ} {d k : ℕ}

theorem join_rank (P : Table (V ⊕ W) d) :
    totalRank P = totalRank (fun i => P (.inl i)) + totalRank (fun j => P (.inr j)) := by
  exact Fintype.sum_sum_type _

theorem padded_left (P : Table V d) : score (Sum.elim P (0 : Table W d)) = score P := by
  rw [score,join_rank]
  simp [totalRank,score]

theorem padded_right (Q : Table W d) : score (Sum.elim (0 : Table V d) Q) = score Q := by
  rw [score,join_rank]
  simp [totalRank,score]

theorem join_lower (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) (hz : 0 ≤ z) :
    max (envelope F G.Adj z) (envelope F H.Adj z) ≤ envelope F (graphJoin G H).Adj z := by
  apply max_le
  · refine envelope_le hz fun d hd P hp => ?_
    simpa only [padded_left] using (join_zero_right H hp hz).le_envelope hd
  · refine envelope_le hz fun d hd P hp => ?_
    simpa only [padded_right] using (join_zero_left G hp hz).le_envelope hd

/-- The largest right projection removes r dimensions. An extra price
of (a - card W) r remains even when the other right projections are smaller. -/
theorem join_tradeoff {P : Table (V ⊕ W) d} (hp : Fits F (graphJoin G H).Adj z P)
    (hz : 0 ≤ z) (hu : z < 1) (ha : envelope .complex G.Adj (z/(1-z)) ≤ a) :
    ∃ r : ℕ, (∀ w, (P (.inr w)).rank ≤ r) ∧
      (totalRank P : ℝ) + (a-Fintype.card W) * r ≤ a*d := by
  obtain ⟨hl,_,hc⟩ := fits_join_iff.mp hp
  have ex : ∃ R : Square d, IsProjection R ∧
      (∀ w, (P (.inr w)).rank ≤ R.rank) ∧ ∀ v, ‖R * P (.inl v)‖ ≤ z := by
    cases isEmpty_or_nonempty W with
    | inl h => exact ⟨0,projection_zero _,fun w => isEmptyElim w,fun v => by simpa using hz⟩
    | inr h =>
      obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
        (fun j => (P (.inr j)).rank) Finset.univ_nonempty
      refine ⟨P (.inr w),hp.proj _,fun u => hw u (Finset.mem_univ _),fun v => ?_⟩
      rw [norm_reverse (hp.proj _) (hp.proj _)]
      exact hc v w
  obtain ⟨R,hr,hm,hx⟩ := ex
  have h₁ := (same_radius_bound (Residual.complement hr) hl
    (fun i => by rw [sub_sub_cancel]; exact hx i) hz hu).trans
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
  have h₂ : totalRank (fun w => P (.inr w)) ≤ Fintype.card W * R.rank := by
    exact (Finset.sum_le_card_nsmul Finset.univ _ _ (fun w _ => hm w)).trans_eq (by simp)
  have h₃ : (totalRank (fun w => P (.inr w)) : ℝ) ≤ (Fintype.card W:ℝ) * R.rank :=
    by exact_mod_cast h₂
  have h₄ : (R.rank:ℝ) + (1-R).rank = d := by exact_mod_cast Residual.complement_rank hr
  refine ⟨R.rank,hm,?_⟩
  rw [join_rank,Nat.cast_add]
  nlinarith [congrArg (fun x : ℝ => a*x) h₄]

theorem join_cap (hz : 0 ≤ z) (hu : z < 1) (ha : envelope .complex G.Adj (z/(1-z)) ≤ a)
    (hh : (Fintype.card W : ℝ) ≤ a) :
    envelope F (graphJoin G H).Adj z ≤ a := by
  refine envelope_le hz fun d hd P hp => ?_
  obtain ⟨r,_,hr⟩ := join_tradeoff hp hz hu ha
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg r))).trans hr)

/-- The independent side attains the cap in every order, even over ℚ. -/
theorem join_constant (F : Coeff) (hd : 0 < d) (h : strict .complex G.Adj ≤ k) :
    optimum F (graphJoin G (⊥ : SimpleGraph (Fin k))).Adj d 0 = k := by
  have hc : envelope .complex G.Adj (0/(1-0)) ≤ k := by simpa [strict] using h
  apply le_antisymm
  · exact (optimum_le_envelope F _ hd le_rfl).trans (join_cap le_rfl zero_lt_one hc (by simp))
  · let H : SimpleGraph (Fin k) := ⊥
    obtain ⟨P,hp,hs⟩ := optimum_attained F H.Adj d (le_refl (0:ℝ))
    have ht : optimum F H.Adj d 0 = k := by
      rw [show H.Adj = (fun _ _ : Fin k => False) from
        funext fun u => funext fun v => propext (SimpleGraph.bot_adj u v)]
      simpa using edgeless (V := Fin k) F hd (le_refl (0:ℝ))
    exact (hs.trans ht).symm.le.trans ((padded_right (V := V) P).symm.le.trans
      (join_zero_left G hp le_rfl).le_optimum)

end BoundaryDomains
