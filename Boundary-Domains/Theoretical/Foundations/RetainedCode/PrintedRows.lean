import Theoretical.Foundations.RetainedCode.RowsSurvive
import Theoretical.Foundations.RetainedCode.LabelKept
import Theoretical.Foundations.EffectiveGraphs.LabelEquivalences

/-! # The printed names are an onto clique partition of the actual graph -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle} {m n d k : ℕ} {G : Arena m n}
variable {H : Games} {e i j : ℕ}

theorem Games.kept_rows (H : Games) (e) (hs : H.survive e) :
    (∀ i < (H.keptGraph e).n, H.keptLabel (e,i) < H.questions e) ∧
    (∀ a < H.questions e, ∃ i < (H.keptGraph e).n, H.keptLabel (e,i) = a) ∧
    ∀ i < (H.keptGraph e).n, ∀ j < (H.keptGraph e).n,
      i ≠ j → H.keptLabel (e,i) = H.keptLabel (e,j) → (H.keptGraph e).edge i j := by
  obtain ⟨v,hv,hc⟩ := H.kept_numbering e
  rw [hv]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨u,hu⟩ := v.surjective ⟨i,hi⟩
    have he : (v u).val = i := congrArg Fin.val hu
    rw [← he,hc]
    exact u.val.1.isLt
  · intro a ha
    obtain ⟨b,hb⟩ := (H.survive_iff e).mp hs ⟨a,ha⟩
    let u : (H.arena e).vertices :=
      ⟨(⟨a,ha⟩,b),((H.arena e).vertex_iff _).mpr hb⟩
    exact ⟨v u,(v u).isLt,hc u⟩
  · intro i hi j hj hn he
    refine ⟨hi,hj,?_⟩
    obtain ⟨u,hu⟩ := v.surjective ⟨i,hi⟩
    obtain ⟨w,hw⟩ := v.surjective ⟨j,hj⟩
    have h₁ : (v u).val = i := congrArg Fin.val hu
    have h₂ : (v w).val = j := congrArg Fin.val hw
    rw [← h₁,← h₂,hc,hc] at he
    erw [← hu,← hw,label_adj]
    refine ⟨?_,.inl (.inl (Fin.ext he))⟩
    intro ht
    have heq : u = w := Subtype.ext (Option.some.inj ht)
    exact hn (h₁.symm.trans ((congrArg (fun z => (v z).val) heq).trans h₂))

end BoundaryDomains.Effective
