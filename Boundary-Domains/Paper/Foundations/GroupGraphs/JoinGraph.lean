import Paper.Foundations.GroupGraphs.WeightedGraph
import Paper.Foundations.GroupGraphs.JoinSize

/-! # Theorem 25.2 with the hypotheses of the join estimate discharged -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

open Compiler

theorem complete_unit_join {W : Type} [Fintype W] {H : SimpleGraph W} {B : ℕ}
    (hb : 3 ≤ B) (hs : ∀ d, 0 < d → optimum .complex H.Adj d 0 ≤ (B:ℝ)-1)
    (hw : ∀ t, 0 < t → t ≤ 1/2^27 → IsGreatest (spectrum .complex H.Adj t) (B:ℝ))
    (F : Coeff) :
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
    (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
    strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) := by
  have he : ((B-1:ℕ):ℝ) = (B:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have ha : strict .complex H.Adj ≤ ((B-1:ℕ):ℝ) := by
    rw [he]
    exact envelope_le le_rfl fun _ hd _ hp => hp.le_optimum.trans (hs _ hd)
  have hc (t) (ht : 0 < t) (hu : t ≤ 1/2^27) :
      envelope .complex H.Adj t ≤ ((B-1:ℕ):ℝ)+1 := by
    rw [he,sub_add_cancel]
    exact (hw t ht hu).csSup_eq.le
  have hr (t) (ht : 0 < t) (hu : t ≤ 1/2^27) :
      ∃ d, Reaches .complex H.Adj t (((B-1:ℕ):ℝ)+1) d := by
    obtain ⟨d,hd,P,hp,hv⟩ := (hw t ht hu).1
    rw [he,sub_add_cancel]
    exact ⟨d,hd,P,hp,hv.ge⟩
  simpa only [he,sub_add_cancel] using unit_join F ha hc hr

theorem unit_graph :
    ∃ p : Test unitCopies 2 718 → Row (Register 2 718), ∃ H : SimpleGraph (GlobalGraph p),
      let B := globalQuota p
      let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
      3 ≤ B ∧ G.Connected ∧ Fintype.card (GlobalGraph p ⊕ Fin (B-1)) = 12*B-1 ∧
      ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
        (∀ t, 0 < t → t ≤ 1/2^28 → IsGreatest (spectrum F G.Adj t) (B:ℝ)) ∧
        strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ) := by
  obtain ⟨p,H,hc,_,hs,hw⟩ := weighted_graph
  have hb := quota_lower p
  have : Nonempty (GlobalGraph p) := Fintype.card_pos_iff.mp
    (by rw [hc];exact Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) hb))
  refine ⟨p,H,hb,connected_join H ?_,size_of_join hc hb,complete_unit_join hb hs hw⟩
  exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide) hb)

end BoundaryDomains.RootTable
