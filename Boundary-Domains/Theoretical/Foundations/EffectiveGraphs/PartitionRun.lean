import Theoretical.Foundations.EffectiveGraphs.GraphRun

/-! # Construction from tests on valid vertices -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {T : A → Graph}

theorem Run.graph_fin (hn : Run X (fun a => (T a).n))
    {r : A × ℕ × ℕ → Prop} (hr : Computes X r)
    (he : ∀ a (i j : Fin (T a).n), r (a,i.val,j.val) ↔ (T a).G.Adj i j) :
    Run X T := by
  apply Run.graph hn
  apply ((Run.snd.left.nlt (hn.comp Run.fst)).and
    ((Run.snd.right.nlt (hn.comp Run.fst)).and hr)).ext
  rintro ⟨a,i,j⟩
  exact ⟨fun ⟨hi,hj,h⟩ => ⟨hi,hj,(he a ⟨i,hi⟩ ⟨j,hj⟩).mp h⟩,
    fun ⟨hi,hj,h⟩ => ⟨hi,hj,(he a ⟨i,hi⟩ ⟨j,hj⟩).mpr h⟩⟩

end BoundaryDomains.Effective
