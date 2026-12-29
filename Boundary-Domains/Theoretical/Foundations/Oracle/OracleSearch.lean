import Theoretical.Foundations.Oracle.AtomLogic
import Theoretical.Foundations.Oracle.RawSearch

/-! # Search over a numbered type and semidecision -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Computes.select {r : A × B → Prop}
    (hr : Computes X r) (h : ∀ a, ∃ b, r (a,b)) :
    ∃ f : A → B, Run X f ∧ ∀ a, r (a, f a) := by
  have hc : Computes X (fun p : A × ℕ => r (p.1,read p.2)) :=
    hr.comp (Run.fst.pair (Run.decode.comp Run.snd))
  have hex (a : A) : ∃ i : ℕ, r (a,(read i : B)) := by
    obtain ⟨b,hb⟩ := h a
    obtain ⟨i,rfl⟩ := Alphabet.onto b
    exact ⟨i,hb⟩
  exact ⟨_,Run.decode.comp (hc.first hex),fun a => Nat.find_spec (hex a)⟩

theorem Run.of_graph {r : A × B → Prop}
    (hr : Computes X r) (he : ∀ a b, r (a,b) ↔ f a = b) : Run X f := by
  obtain ⟨u,hu,hs⟩ := hr.select (fun a => ⟨f a,(he _ _).mpr rfl⟩)
  exact hu.ext (fun a => ((he _ _).mp (hs a)).symm)

theorem Computes.lists (hp : Computes X p) : Lists X p := by
  exact ⟨_,hp.comp (Run.fst (B:=ℕ)),fun a =>
    ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩

theorem Lists.ext (hp : Lists X p) (he : ∀ a, p a ↔ q a) : Lists X q := by
  rw [← funext (fun a => propext (he a))]
  exact hp

theorem Lists.swap (hp : Lists Y p) (hy : Run X Y) : Lists X p := by
  obtain ⟨r,hr,he⟩ := hp
  exact ⟨r,hr.swap hy,he⟩

theorem Lists.lift (hp : Lists Zero p) : Lists X p := by
  exact hp.swap (.const 0)

theorem Lists.comp {P : B → Prop} (h : Lists X P) (hf : Run X f) :
    Lists X (fun a => P (f a)) := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨_,hr.comp ((hf.comp Run.fst).pair Run.snd),fun _ => he _⟩

theorem Lists.select {r : A × B → Prop}
    (hr : Lists X r) (h : ∀ a, ∃ b, r (a,b)) :
    ∃ f : A → B, Run X f ∧ ∀ a, r (a, f a) := by
  obtain ⟨s,hs,e⟩ := hr
  have haux : Computes X (fun p : A × B × ℕ => s ((p.1,p.2.1),p.2.2)) :=
    hs.comp ((Run.fst.pair Run.snd.left).pair Run.snd.right)
  have hex (a : A) : ∃ v : B × ℕ, s ((a,v.1),v.2) := by
    obtain ⟨b,hb⟩ := h a
    obtain ⟨t,ht⟩ := (e _).mp hb
    exact ⟨(b,t),ht⟩
  obtain ⟨u,hu,he⟩ := haux.select hex
  exact ⟨_,hu.left,fun a => (e _).mpr ⟨(u a).2,he a⟩⟩

theorem Lists.exists_code {r : A × B → Prop} (hr : Lists X r) :
    Lists X (fun a => ∃ b, r (a,b)) := by
  obtain ⟨s,hs,e⟩ := hr
  have haux : Computes X (fun p : A × ℕ => s ((p.1,read p.2.unpair.1),p.2.unpair.2)) :=
    hs.comp ((Run.fst.pair (Run.decode.comp Run.snd.unpair.left)).pair Run.snd.unpair.right)
  refine ⟨_,haux,fun a => ?_⟩
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,rfl⟩ := Alphabet.onto b
    obtain ⟨j,hj⟩ := (e _).mp hb
    exact ⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using hj⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,(e _).mpr ⟨_,hk⟩⟩

theorem Lists.and (hp : Lists X p) (hq : Lists X q) : Lists X (fun a => p a ∧ q a) := by
  obtain ⟨r,hr,er⟩ := hp
  obtain ⟨s,hs,es⟩ := hq
  have h : Computes X (fun v : A × ℕ × ℕ => r (v.1,v.2.1) ∧ s (v.1,v.2.2)) :=
    (hr.comp (Run.fst.pair Run.snd.left)).and (hs.comp (Run.fst.pair Run.snd.right))
  apply h.lists.exists_code.ext
  intro a
  rw [er,es]
  exact ⟨fun ⟨ij,hi,hj⟩ => ⟨⟨ij.1,hi⟩,ij.2,hj⟩,
    fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨(i,j),hi,hj⟩⟩

theorem Lists.or (hp : Lists X p) (hq : Lists X q) : Lists X (fun a => p a ∨ q a) := by
  obtain ⟨r,hr,er⟩ := hp
  obtain ⟨s,hs,es⟩ := hq
  refine ⟨_,hr.or hs,fun a => ?_⟩
  simp only [er,es,exists_or]

theorem Lists.decide (hp : Lists X p) (hn : Lists X (fun a => ¬p a)) : Computes X p := by
  obtain ⟨r,hr,er⟩ := hp
  obtain ⟨s,hs,es⟩ := hn
  have hex (a : A) : ∃ t, r (a,t) ∨ s (a,t) := by
    rw [exists_or,← er,← es]
    exact em _
  obtain ⟨u,hu,he⟩ := (hr.or hs).select hex
  refine (hr.comp (Run.id.pair hu)).ext (fun a => ?_)
  exact ⟨fun h => (er _).mpr ⟨_,h⟩,fun h =>
    (he a).resolve_right (fun y => (es _).mpr ⟨_,y⟩ h)⟩

end BoundaryDomains.Effective
