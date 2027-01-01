import Statement.Reader

/-! Step positions, ordered copies, reference pairs, and supports of the test vertices. -/

noncomputable section
namespace Fifteen

/-- A running axis counter for one signed list of words. `none` in `prev`
starts a word at axis zero. An empty word has one step with no letter.
A set direction bit asks to traverse the installed copy backwards. -/
structure Formula (X : Type) where
  n : ℕ
  cap : n ≤ 12
  prev : Fin n → Option (Fin n)
  before : ∀ k l, prev k = some l → l < k
  act : Fin n → Option (X × Bool)
  terms : Finset (Fin n)
  first : Fin n
  mem : first ∈ terms
  neg : Fin n → Bool
  weight : ℕ
  pos : 0 < weight

variable {X I : Type}

def original : Site := ⟨1,2,by decide⟩

abbrev Ref := {p : Axis × Axis // p.1 < p.2}
abbrev Triangle := {p : Axis × Axis // 0 < p.1 ∧ p.1 < p.2}

def sorted (s : Site) : Ref :=
  if h : s.i < s.j then ⟨(s.i,s.j),h⟩ else ⟨(s.j,s.i),lt_of_le_of_ne (not_lt.mp h) s.ne.symm⟩

def refSite (p : Ref) : Site := ⟨p.1.1,p.1.2,p.2.ne⟩

def zeroSite (i : Axis) (h : 0 < i) : Site := ⟨0,i,h.ne⟩
def triSite (t : Triangle) : Site := ⟨t.1.1,t.1.2,t.2.2.ne⟩

def starSite (k : Fin 14) : Site := ⟨0,k.succ,(Fin.succ_ne_zero _).symm⟩

namespace Formula
variable (f : Formula X)

def dst (k : Fin f.n) : Axis := ⟨k.val + 3, by have := f.cap; omega⟩

def src (k : Fin f.n) : Axis :=
  match f.prev k with
  | none => 0
  | some l => f.dst l

theorem dst_hi (k) : 3 ≤ f.dst k := by
  change 3 ≤ k.val + 3
  omega

theorem dst_inj : Function.Injective f.dst := by
  intro k l h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

theorem src_range (k) : f.src k = 0 ∨ 3 ≤ f.src k := by
  unfold src
  split
  · exact .inl rfl
  · exact .inr (f.dst_hi _)

theorem src_lt (k) : f.src k < f.dst k := by
  unfold src
  split
  · exact lt_of_lt_of_le (by decide) (f.dst_hi k)
  · next l h =>
    exact Nat.add_lt_add_right (f.before k l h) 3

def path (k : Fin f.n) : Site := ⟨f.src k,f.dst k,(f.src_lt k).ne⟩

def signPair (k) (h : k ∈ f.terms.erase f.first) : Site :=
  ⟨f.dst f.first,f.dst k, f.dst_inj.ne (Finset.mem_erase.mp h).1.symm⟩

def signBit (k : Fin f.n) : Bool := !(f.neg f.first ^^ f.neg k)

def signSupport : Finset Axis := f.terms.image f.dst
def recordSupport : Finset Axis := insert 0 (Finset.univ.image f.dst)

end Formula

abbrev Copy (P : I → Formula X) :=
  Σ i : I, {k : Fin (P i).n // ((P i).act k).isSome}

abbrev Main (P : I → Formula X) := Ref ⊕ X ⊕ Copy P
abbrev Test (P : I → Formula X) := Triangle ⊕ Copy P ⊕ I

variable (P : I → Formula X)

def letter (c : Copy P) : X × Bool := ((P c.1).act c.2.1).get c.2.2

def copySite (c : Copy P) : Site :=
  let p := (P c.1).path c.2.1
  if (letter P c).2 then p.flip else p

/-- The two copy references are always used in the installation direction.
These are the only four positions in the copy test. -/
structure CopyAxes where
  s : Site
  i1 : s.i ≠ 1
  i2 : s.i ≠ 2
  j1 : s.j ≠ 1
  j2 : s.j ≠ 2

def copyAxes (c : Copy P) : CopyAxes := by
  have ha := (P c.1).src_range c.2.1
  have hb := (P c.1).dst_hi c.2.1
  have sep : ∀ a : Axis, a = 0 ∨ 3 ≤ a → a ≠ 1 ∧ a ≠ 2 := by decide
  have ⟨ha1,ha2⟩ := sep _ ha
  have ⟨hb1,hb2⟩ := sep _ (.inr hb)
  refine ⟨copySite P c, ?_, ?_, ?_, ?_⟩ <;>
    simp only [copySite,Formula.path,Site.flip] <;> split <;> assumption

def side₁ (a : CopyAxes) : Site := ⟨1,a.s.i,a.i1.symm⟩
def side₂ (a : CopyAxes) : Site := ⟨2,a.s.j,a.j2.symm⟩

def wiring : Main P → Site
  | .inl p => refSite p
  | .inr (.inl _) => original
  | .inr (.inr c) => copySite P c

def support : Test P → Finset Axis
  | .inl t => {0,t.1.1,t.1.2}
  | .inr (.inl c) => {1,2,(copySite P c).i,(copySite P c).j}
  | .inr (.inr i) => (P i).signSupport

def refOut (s : Site) (b : Bool) : Deck (Main P) := output (.inl (sorted s)) b
def varOut (x : X) : Deck (Main P) := output (.inr (.inl x)) true
def copyOut (c : Copy P) : Deck (Main P) := output (.inr (.inr c)) true

def stepOut (i : I) (k : Fin (P i).n) : Deck (Main P) :=
  if h : ((P i).act k).isSome then copyOut P ⟨i,k,h⟩
  else refOut P ((P i).path k) true

/-- The complete list of external neighbors of each private zero axis. -/
inductive Link : Test P → Deck (Main P) → Prop
  | off (t : Test P) (i) (h : i ∉ support P t) : Link t (.inl i)
  | left (t : Triangle) : Link (.inl t) (refOut P (zeroSite t.1.1 t.2.1) true)
  | right (t : Triangle) : Link (.inl t) (refOut P (zeroSite t.1.2 (t.2.1.trans t.2.2)) true)
  | base (t : Triangle) : Link (.inl t) (refOut P (triSite t) true)
  | orig (c : Copy P) : Link (.inr (.inl c)) (varOut P (letter P c).1)
  | replica (c : Copy P) : Link (.inr (.inl c)) (copyOut P c)
  | side₁ (c : Copy P) : Link (.inr (.inl c)) (refOut P (Fifteen.side₁ (copyAxes P c)) true)
  | side₂ (c : Copy P) : Link (.inr (.inl c)) (refOut P (Fifteen.side₂ (copyAxes P c)) true)
  | sign (i : I) (k) (h : k ∈ (P i).terms.erase (P i).first) :
      Link (.inr (.inr i)) (refOut P ((P i).signPair k h) ((P i).signBit k))

end Fifteen
end
