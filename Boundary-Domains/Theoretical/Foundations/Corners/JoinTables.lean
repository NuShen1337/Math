import Statement.Foundations.Experiments.JoinData
import Theoretical.Foundations.Tables.Edge

/-! # The two restrictions of a join table -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Coeff} {z : ℝ} {d : ℕ}

theorem join_left {u v : V} :
    (graphJoin G H).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  rw [graphJoin,SimpleGraph.compl_adj,SimpleGraph.sum_adj_inl,SimpleGraph.compl_adj]
  simp only [ne_eq, Sum.inl.injEq]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨h.ne,fun h' => h'.2 h⟩⟩

theorem join_right {u v : W} :
    (graphJoin G H).Adj (.inr u) (.inr v) ↔ H.Adj u v := by
  rw [graphJoin,SimpleGraph.compl_adj,SimpleGraph.sum_adj_inr,SimpleGraph.compl_adj]
  simp only [ne_eq, Sum.inr.injEq]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨h.ne,fun h' => h'.2 h⟩⟩

theorem join_cross (u : V) (v : W) : (graphJoin G H).Adj (.inl u) (.inr v) := by
  simp [graphJoin,SimpleGraph.compl_adj,SimpleGraph.sum_adj]

theorem norm_reverse {P Q : Square d} (hp : IsProjection P) (hq : IsProjection Q) :
    ‖P*Q‖ = ‖Q*P‖ := by
  rw [← l2_opNorm_conjTranspose,conjTranspose_mul,hp.hermitian,hq.hermitian]

theorem fits_join_iff {P : Table (V ⊕ W) d} :
    Fits F (graphJoin G H).Adj z P ↔
      Fits F G.Adj z (fun u => P (.inl u)) ∧ Fits F H.Adj z (fun v => P (.inr v)) ∧
      ∀ u v, ‖P (.inl u)*P (.inr v)‖ ≤ z := by
  constructor
  · intro h
    exact ⟨⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ e => h.edge _ _ (join_left.mpr e)⟩,
      ⟨fun _ => h.proj _,fun _ => h.coeff _,fun _ _ e => h.edge _ _ (join_right.mpr e)⟩,
      fun u v => h.edge _ _ (join_cross u v)⟩
  · rintro ⟨hl,hr,hc⟩
    constructor
    · rintro (u|v)
      · exact hl.proj u
      · exact hr.proj v
    · rintro (u|v)
      · exact hl.coeff u
      · exact hr.coeff v
    · rintro (u|u) (v|v) h
      · exact hl.edge u v (join_left.mp h)
      · exact hc u v
      · rw [norm_reverse (hr.proj u) (hl.proj v)]
        exact hc v u
      · exact hr.edge u v (join_right.mp h)

theorem join_zero_left (G : SimpleGraph V) {Q : Table W d} (hq : Fits F H.Adj z Q)
    (hz : 0 ≤ z) : Fits F (graphJoin G H).Adj z (Sum.elim 0 Q) := by
  exact fits_join_iff.mpr ⟨fits_zero F G.Adj d hz,hq,fun _ _ => by simpa using hz⟩

theorem join_zero_right (H : SimpleGraph W) {P : Table V d} (hp : Fits F G.Adj z P)
    (hz : 0 ≤ z) : Fits F (graphJoin G H).Adj z (Sum.elim P 0) := by
  exact fits_join_iff.mpr ⟨hp,fits_zero F H.Adj d hz,fun _ _ => by simpa using hz⟩

end BoundaryDomains
