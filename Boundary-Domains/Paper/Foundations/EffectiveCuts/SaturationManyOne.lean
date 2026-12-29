import Paper.Foundations.GameCoding.UniformSaturation
import Paper.Foundations.EffectiveCuts.LabelledTests

/-! # A common effective reduction supplies both clique data and endpoint equalities -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

theorem MNYCompression.scores (h : MNYCompression) (p : ℕ → Prop) (hp : PiTwo p) :
    ∃ F, Uniform F ∧ ∀ e, HasPartition (F.table e).G (F.m e) ∧
      (F.table e).a ≤ F.m e ∧ (p e ↔ (F.table e).A = F.m e) ∧
      (p e ↔ (F.table e).a = F.m e) := by
  obtain ⟨F,hu,hs⟩ := h.saturation p hp
  refine ⟨F,hu,fun e => ?_⟩
  obtain ⟨hc,hle,hm,hy,hn⟩ := hs e
  refine ⟨hc,hm,⟨fun he => (hy he).1,?_⟩,⟨fun he => (hy he).2,?_⟩⟩
  · intro he
    by_contra hx
    exact (ne_of_lt (hle.trans_lt (hn hx))) he
  · intro he
    by_contra hx
    exact (ne_of_lt (hn hx)) he

theorem strict_equal_hardness (h : MNYCompression) : HardPiTwo StrictEqual := by
  intro p hp
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  refine ⟨_,hu.graph.pair hu.count.toRat,fun e => ?_⟩
  change p e ↔ (F.table e).A = ((F.m e:ℚ):ℝ)
  rw [Rat.cast_natCast]
  exact (hs e).2.2.1

theorem perfect_hardness (h : MNYCompression) : HardPiTwo Perfect := by
  intro p hp
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  refine ⟨_,hu.graph.pair hu.count.toRat,fun e => ?_⟩
  change p e ↔ (F.table e).a = ((F.m e:ℚ):ℝ)
  rw [Rat.cast_natCast]
  exact (hs e).2.2.2

theorem high_hardness (h : MNYCompression) : HardPiTwo High := by
  intro p hp
  obtain ⟨F,hu,hs⟩ := h.scores p hp
  refine ⟨_,hu.graph.pair hu.count.toRat,fun e => ?_⟩
  change p e ↔ ((F.m e:ℚ):ℝ) ≤ (F.table e).a
  rw [Rat.cast_natCast,(hs e).2.2.2]
  exact ⟨Eq.ge,fun h => le_antisymm (hs e).2.1 h⟩

end BoundaryDomains.Effective
