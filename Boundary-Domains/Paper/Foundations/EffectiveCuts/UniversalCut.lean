import Paper.Foundations.EffectiveCuts.UnitValues
import Paper.Foundations.EffectiveCuts.RealClip
import Theoretical.Foundations.EffectiveCuts.MultipleShift

/-! # Uniform clipping for a signed rational comparison with a fixed offset -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.cut (U : UnitGraph) {T : A → Graph} {r : A → ℚ} {l : A → ℕ}
    {δ : ℚ} (hδ : 0 ≤ δ) (ht : Run Zero T) (hr : Run Zero r) (hl : Run Zero l) :
    ∃ (Y : A → Graph) (M s : A → ℕ), Run Zero Y ∧ Run Zero M ∧ Run Zero s ∧
      ∀ a, l a < s a ∧ U.zone (Y a) ∧ (Y a).G.Connected ∧
        Clip.plateau (Y a).G (M a) ∧ (Y a).A = (M a:ℝ) ∧
        (Y a).v = max 0 ((δ:ℝ) + s a * ((T a).a - (r a:ℝ))) := by
  obtain ⟨N,R,hR⟩ := rational_shift_graph hδ
  obtain ⟨s,p,b,hs,hp,hb,he⟩ := hr.multiple hl
  let H := fun a => (((T a).copies (s a)).union R).union (Graph.empty (b a))
  have hH : Run Zero H := ((ht.copies hs).union (.const R)).union hb.empty
  have hN := hp.nadd (.const N)
  refine ⟨_,_,s,hH.raise hN U,hH.mass hN U,hs,fun a => ?_⟩
  obtain ⟨hc,hp,ha,hv⟩ := U.formula (H a) (p a+N)
  refine ⟨(he a).1,U.in_zone _ _,hc,hp,ha,hv.trans ?_⟩
  congr 1
  unfold H
  rw [Graph.union_soft,Graph.union_soft,Graph.copies_soft,Graph.empty_soft,hR]
  rw [Nat.cast_add,mul_sub,(he a).2]
  ring

end BoundaryDomains.Effective
