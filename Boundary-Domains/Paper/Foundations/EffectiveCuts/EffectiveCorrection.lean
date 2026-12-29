import Paper.Foundations.EffectiveCuts.UnitValues
import Paper.Foundations.EffectiveCuts.RealClip

/-! # A uniform shift of an integer comparison by a prescribed rational -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem UnitGraph.shift (U : UnitGraph) {T : A → Graph} {m : A → ℕ} {δ : ℚ}
    (hδ : 0 ≤ δ) (ht : Run Zero T) (hm : Run Zero m) :
    ∃ (Y : A → Graph) (M : A → ℕ), Run Zero Y ∧ Run Zero M ∧
      ∀ a, U.zone (Y a) ∧ (Y a).G.Connected ∧ Clip.plateau (Y a).G (M a) ∧
        (Y a).A = M a ∧ (Y a).v = max 0 ((δ:ℝ) - ((m a:ℝ) - (T a).a)) := by
  obtain ⟨N,R,hR⟩ := rational_shift_graph hδ
  have hH := ht.union (.const R)
  have hM := hm.nadd (.const N)
  refine ⟨_,_,hH.raise hM U,hH.mass hM U,fun a => ?_⟩
  obtain ⟨hc,hp,ha,hv⟩ := U.formula ((T a).union R) (m a+N)
  refine ⟨U.in_zone _ _,hc,hp,ha,hv.trans ?_⟩
  rw [Graph.union_soft,hR,Nat.cast_add]
  congr 1
  ring

end BoundaryDomains.Effective
