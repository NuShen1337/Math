import Paper.Foundations.SingleProjection.JoinAtRadius

/-! # An explicit positive source window for the limiting join bound -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W : Type*} [Fintype V] [Fintype W] {d : ℕ} {w : ℝ}

theorem weighted_corner {P : Table V d} {G : SimpleGraph V}
    (hp : Fits .complex G.Adj w P) {a : ℝ} (ha : envelope .complex G.Adj w ≤ a) :
    score P * d ≤ a * d := by
  by_cases hd : d = 0
  · subst d
    rw [Nat.cast_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((hp.le_envelope (Nat.pos_of_ne_zero hd)).trans ha)
    (Nat.cast_nonneg _)

theorem join_envelope_at (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) (hw : 0 < w) :
    let r := min (1/2) (w/4)
    let z := r^3 / ((Fintype.card V:ℝ)+1)
    0 < z ∧ envelope F (graphJoin G H).Adj z ≤
      max (envelope .complex G.Adj w) (envelope .complex H.Adj w) := by
  intro r z
  have hz : 0 < z := (concrete_radius (Fintype.card V) hw).1
  refine ⟨hz,envelope_le hz.le fun m hm T ht => ?_⟩
  obtain ⟨E,P,Q,_,he,hp,hq,_,_,hs⟩ := split_at_window G H F hw T ht
  have hu := weighted_corner (G:=G) hp (le_max_left _ (envelope .complex H.Adj w))
  have hv := weighted_corner (G:=H) hq (le_max_right (envelope .complex G.Adj w) _)
  have h := hs.le.trans (add_le_add hu hv)
  rw [← mul_add,← Nat.cast_add,he] at h
  exact le_of_mul_le_mul_right h (by positivity)

end BoundaryDomains.OrderAudit
