import Theoretical.Foundations.Oracle.PiLogic

/-! # Embedding and conjunction at level three -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem PiThree.ext (hp : PiThree p) (he : ∀ a, p a ↔ q a) : PiThree q := by
  rw [← funext (fun a => propext (he a))]
  exact hp

theorem PiThree.of_negatives {r : A × ℕ → Prop} (h : PiTwo r) :
    PiThree (fun a => ∀ i, ¬r (a,i)) := by
  obtain ⟨s,hs,es⟩ := h
  have haux : Computes Zero (fun z : A × ℕ × ℕ × ℕ =>
      ¬ s ((z.1,z.2.1),z.2.2)) :=
    hs.not.comp ((Run.fst.pair Run.snd.left).pair Run.snd.right)
  exact ⟨_,haux,fun a => by simp only [es,not_forall,not_exists]⟩

theorem PiTwo.piThree (hp : PiTwo p) : PiThree p := by
  obtain ⟨s,hs,es⟩ := hp
  have haux : Computes Zero (fun z : A × ℕ × ℕ × ℕ => s (z.1,z.2.1,z.2.2.1)) :=
    hs.comp (Run.fst.pair (Run.snd.left.pair Run.snd.right.left))
  exact ⟨_,haux,fun a => by simp only [es,forall_const]⟩

theorem PiThree.and (hp : PiThree p) (hq : PiThree q) :
    PiThree (fun a => p a ∧ q a) := by
  obtain ⟨r,hr,er⟩ := hp
  obtain ⟨s,hs,es⟩ := hq
  have haux : Computes Zero (fun z : A × ℕ × ℕ × ℕ =>
      r (z.1,z.2.1,z.2.2.1.unpair.1,z.2.2.2) ∧ s (z.1,z.2.1,z.2.2.1.unpair.2,z.2.2.2)) :=
    (hr.comp (Run.fst.pair (Run.snd.left.pair
      (Run.snd.right.left.unpair.left.pair Run.snd.right.right)))).and
    (hs.comp (Run.fst.pair (Run.snd.left.pair
      (Run.snd.right.left.unpair.right.pair Run.snd.right.right))))
  refine ⟨_,haux,fun a => ?_⟩
  simp only [er,es]
  constructor
  · rintro ⟨h,g⟩ i
    obtain ⟨x,hx⟩ := h i
    obtain ⟨y,hy⟩ := g i
    exact ⟨Nat.pair x y,fun k => by simpa only [Nat.unpair_pair] using And.intro (hx k) (hy k)⟩
  · intro h
    constructor
    · intro i
      obtain ⟨m,hm⟩ := h i
      exact ⟨_,fun k => (hm k).1⟩
    · intro i
      obtain ⟨m,hm⟩ := h i
      exact ⟨_,fun k => (hm k).2⟩

end BoundaryDomains.Effective
