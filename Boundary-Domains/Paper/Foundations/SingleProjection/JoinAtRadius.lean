import Theoretical.Foundations.SingleProjection.WeightCorners
import Paper.Foundations.Packing.JoinSoft

/-! # Both sides retain every rank at the explicit join window -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W : Type*} [Fintype V] [Fintype W] {d : ℕ} {w : ℝ}

theorem split_at_window (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) (hw : 0 < w) :
    let r := min (1/2) (w/4)
    let z := r^3 / ((Fintype.card V:ℝ)+1)
    ∀ T : Table (V ⊕ W) d, Fits F (graphJoin G H).Adj z T →
      ∃ (E : Square d) (P : Table V E.rank) (Q : Table W (1-E).rank),
      IsProjection E ∧ E.rank + (1-E).rank = d ∧
      Fits .complex G.Adj w P ∧ Fits .complex H.Adj w Q ∧
      (∀ v, (P v).rank = (T (.inl v)).rank) ∧ (∀ u, (Q u).rank = (T (.inr u)).rank) ∧
      score T * d = score P * E.rank + score Q * (1-E).rank := by
  intro r z T ht
  obtain ⟨_,hr,hu,hn,_,he⟩ := concrete_radius (Fintype.card V) hw
  obtain ⟨hl,hq,hc⟩ := fits_join_iff.mp ht
  obtain ⟨E,hE,hi,hj⟩ := separate_join (Q := fun j => T (.inr j)) hl.proj hc hr hn
  obtain ⟨P,hP,hv⟩ := corner_compression hE hl hi hu
  obtain ⟨Q,hQ,hx⟩ := corner_compression (Residual.complement hE) hq
    (fun j => by rw [sub_sub_cancel]; exact hj j) hu
  refine ⟨E,P,Q,hE,Residual.complement_rank hE,hP.widen he,hQ.widen he,hv,hx,?_⟩
  rw [score_times_order,score_times_order,score_times_order,join_rank,Nat.cast_add]
  simp only [totalRank,hv,hx]

end BoundaryDomains.OrderAudit
