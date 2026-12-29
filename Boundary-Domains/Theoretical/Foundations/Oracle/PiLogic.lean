import Theoretical.Foundations.Oracle.JumpClosed

/-! # Operations on languages at the second arithmetical level -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem ManyOne.trans {r : B → Prop} {s : C → Prop} (h : ManyOne p r)
    (g : ManyOne r s) : ManyOne p s := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨k,hk,ek⟩ := g
  exact ⟨_,hk.comp hf,fun _ => (ef _).trans (ek _)⟩

theorem ManyOne.compl {r : B → Prop} (h : ManyOne p r) :
    ManyOne (fun a => ¬p a) (fun b => ¬r b) := by
  obtain ⟨f,hf,ef⟩ := h
  exact ⟨_,hf,fun _ => not_congr (ef _)⟩

theorem ManyOne.pull {r : B → Prop} (h : ManyOne p r) (g : Lists X r) :
    Lists X p := by
  obtain ⟨f,hf,ef⟩ := h
  exact (g.comp hf.lift).ext (fun _ => (ef _).symm)

theorem PiTwo.ext (hp : PiTwo p) (he : ∀ a, p a ↔ q a) : PiTwo q := by
  rw [← funext (fun a => propext (he a))]
  exact hp

theorem PiTwo.comp {r : B → Prop} (h : PiTwo r) (hf : Run Zero f) :
    PiTwo (fun a => r (f a)) := by
  obtain ⟨s,hs,es⟩ := h
  exact ⟨_,hs.comp ((hf.comp Run.fst).pair Run.snd),fun _ => es _⟩

theorem PiTwo.of_all {r : A × ℕ → Prop} (hr : Lists Zero r) :
    PiTwo (fun a => ∀ j, r (a,j)) := by
  obtain ⟨s,hs,es⟩ := hr
  exact ⟨_,hs.comp ((Run.fst.pair Run.snd.left).pair Run.snd.right),
    fun a => forall_congr' (fun j => es (a,j))⟩

theorem PiTwo.tests (hp : PiTwo p) :
    ∃ r : A × ℕ → Prop, Lists Zero r ∧ ∀ a, p a ↔ ∀ j, r (a,j) := by
  obtain ⟨s,hs,es⟩ := hp
  exact ⟨fun z => ∃ i, s (z.1,z.2,i),
    ⟨_,hs.comp (Run.fst.left.pair (Run.fst.right.pair Run.snd)),fun _ => Iff.rfl⟩,es⟩

theorem PiTwo.and (hp : PiTwo p) (hq : PiTwo q) : PiTwo (fun a => p a ∧ q a) := by
  obtain ⟨r,hr,er⟩ := hp.tests
  obtain ⟨s,hs,es⟩ := hq.tests
  refine (PiTwo.of_all (hr.and hs)).ext ?_
  intro a
  simp only [er,es,forall_and]

theorem Computes.piTwo (hp : Computes Zero p) : PiTwo p := by
  exact (PiTwo.of_all (hp.lists.comp Run.fst)).ext (fun _ => ⟨fun h => h 0,fun h _ => h⟩)

theorem Lists.compl_piTwo (hp : Lists Zero p) : PiTwo (fun a => ¬p a) := by
  obtain ⟨r,hr,er⟩ := hp
  exact (PiTwo.of_all hr.not.lists).ext (fun _ => by simp only [er,not_exists])

theorem PiTwo.all_nat {r : A × ℕ → Prop} (hr : PiTwo r) :
    PiTwo (fun a => ∀ i, r (a,i)) := by
  obtain ⟨s,hs,es⟩ := hr.tests
  have hc : Lists Zero (fun z : A × ℕ => s ((z.1,z.2.unpair.1),z.2.unpair.2)) :=
    hs.comp ((Run.fst.pair Run.snd.unpair.left).pair Run.snd.unpair.right)
  refine (PiTwo.of_all hc).ext (fun a => ?_)
  simp only [es]
  exact ⟨fun h i j => by simpa only [Nat.unpair_pair] using h (Nat.pair i j),
    fun h _ => h _ _⟩

theorem ManyOne.piTwo {r : B → Prop} (h : ManyOne p r) (g : PiTwo r) : PiTwo p := by
  obtain ⟨f,hf,ef⟩ := h
  exact (g.comp hf).ext (fun _ => (ef _).symm)

theorem HardPiTwo.trans {r : B → Prop} (hp : HardPiTwo p) (h : ManyOne p r) :
    HardPiTwo r := by
  exact fun _ hq => (hp _ hq).trans h

end BoundaryDomains.Effective
