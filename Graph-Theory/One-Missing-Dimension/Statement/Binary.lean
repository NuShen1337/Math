import Statement.CommonRanks
import Mathlib.Logic.Equiv.Fintype

/-! The graph and its vertex labels, before any proof of feasibility or optimality.
The same adjacency relation is visible to the challenge and to the solution. -/

noncomputable section
namespace TreeRank
open Matrix Module
open scoped Matrix
open PackingToRank (Vertex transfer)
universe u v
variable {V : Type}

/-- Idempotents need not be Hermitian in the algebraic model. -/
structure Packing {A : Type*} [Ring A] (H : SimpleGraph V) (X : V → A) : Prop where
  idem : ∀ i, X i * X i = X i
  edge : ∀ i j, H.Adj i j → X i * X j = 0

structure OrthPacking {K : Type u} [Field K] [StarRing K] {I : Type} [Fintype I] [DecidableEq I]
    (H : SimpleGraph V) (X : V → Mat K I) : Prop extends Packing H X where
  symm : ∀ i, (X i)ᴴ = X i

/-- A partition into cliques, labelled by J. -/
structure Board (V J : Type) where
  graph : SimpleGraph V
  label : V → J
  adjacent : ∀ i j, label i = label j → i ≠ j → graph.Adj i j

section AlgebraicModel
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]

structure Uniform (H : SimpleGraph V) (X : V → End K E) (r : ℕ) : Prop
    extends Packing H X where
  dim : ∀ i, finrank K ↥(LinearMap.range (X i)) = r

def Algebraic (K : Type u) [Field K] (H : SimpleGraph V) (D r : ℕ) : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E)
    (X : V → End K E), finrank K E = D ∧ Uniform H X r

end AlgebraicModel

inductive Rule
  | prod | pass | opp | meet | select
  deriving DecidableEq

def Rule.truth : Rule → Bool → Bool → Bool
  | .prod, b, c => b == c
  | .pass, b, _ => b
  | .opp, b, _ => !b
  | .meet, b, c => b && c
  | .select, b, c => if b then c else true

structure Gate (X : Type) where
  rule : Rule
  x : X
  y : X
  z : X

variable {X Y I J : Type} {A : Type*} [Ring A]

structure Script (X I : Type) where
  gate : I → Gate X
  branch : Bool → X

abbrev Event (X I : Type) := (X × Bool) ⊕ (I × Bool × Bool) ⊕ Bool
abbrev Cell (X I : Type) := X ⊕ I ⊕ Unit

namespace Script

def var (x : X) (b : Bool) : Event X I := .inl (x,b)
def row (i : I) (d : Bool × Bool) : Event X I := .inr (.inl (i,d))
def last (b : Bool) : Event X I := .inr (.inr b)

def label : Event X I → Cell X I
  | .inl (x,_) => .inl x
  | .inr (.inl (i,_)) => .inr (.inl i)
  | .inr (.inr _) => .inr (.inr ())

variable (S : Script X I)

inductive Conflict : Event X I → Event X I → Prop
  | first (i : I) (d : Bool × Bool) : Conflict (var (S.gate i).x (!d.1)) (row i d)
  | second (i : I) (d : Bool × Bool) : Conflict (var (S.gate i).y (!d.2)) (row i d)
  | result (i : I) (d : Bool × Bool) :
      Conflict (var (S.gate i).z (!(S.gate i).rule.truth d.1 d.2)) (row i d)
  | accept (b : Bool) : Conflict (var (S.branch b) false) (last b)
  | reject (b : Bool) : Conflict (var (S.branch b) true) (last (!b))

def board : Board (Event X I) (Cell X I) where
  label := label
  graph := {
    Adj := fun v w => (label v = label w ∧ v ≠ w) ∨ S.Conflict v w ∨ S.Conflict w v
    symm := by
      constructor
      rintro v w (⟨h,hn⟩ | h | h)
      · exact .inl ⟨h.symm, hn.symm⟩
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    loopless := by
      constructor
      rintro v (⟨_,hn⟩ | h | h)
      · exact hn rfl
      · cases h
      · cases h }
  adjacent := fun _ _ h hn => .inl ⟨h,hn⟩

def peers : Event X I → List (Event X I)
  | .inl (x,_) => [var x false, var x true]
  | .inr (.inl (i,_)) => [row i (false,false), row i (false,true),
      row i (true,false), row i (true,true)]
  | .inr (.inr _) => [last false, last true]

def incompatible (S : Script X I) : Event X I → List (Event X I)
  | .inl _ => []
  | .inr (.inl (i,t)) => [var (S.gate i).x (!t.1), var (S.gate i).y (!t.2),
      var (S.gate i).z (!(S.gate i).rule.truth t.1 t.2)]
  | .inr (.inr b) => [var (S.branch b) false, var (S.branch (!b)) true]

def candidates (S : Script X I) (w : Event X I) := peers w ++ S.incompatible w

end Script

structure Triple (X : Type) where
  a : X
  b : X
  c : X

def Conj (Z : X → A) (t : Triple X) : Prop := Z t.a * Z t.b * Z t.a = Z t.c

structure System (X I J : Type) extends Script X I where
  rel : J → Triple X

def Gate.rename (g : Gate X) (e : X → Y) : Gate Y := ⟨g.rule, e g.x, e g.y, e g.z⟩

def prodGate (a b c : X) : Gate X := ⟨.prod, a, b, c⟩

abbrev Split (X : Type) := X ⊕ X ⊕ X ⊕ X ⊕ Unit
namespace Split

def old (x : X) : Split X := .inl x
def y (x : X) : Split X := .inr (.inl x)
def z (x : X) : Split X := .inr (.inr (.inl x))
def w (x : X) : Split X := .inr (.inr (.inr (.inl x)))
def g : Split X := .inr (.inr (.inr (.inr ())))

def equation (x : X) : Bool → Gate (Split X)
  | true => prodGate (y x) (z x) (old x)
  | false => prodGate g (w x) (old x)

def split (S : System X I J) : System (Split X) (I ⊕ X × Bool) (X ⊕ J) where
  gate
    | .inl i => (S.gate i).rename old
    | .inr (x,b) => equation x b
  branch b := old (S.branch b)
  rel
    | .inl x => ⟨g, y x, z x⟩
    | .inr j => ⟨w (S.rel j).a, y (S.rel j).b, z (S.rel j).c⟩

end Split

abbrev Aux (X J : Type) := X ⊕ J × Fin 7
abbrev Laws (I J : Type) := I ⊕ J × Fin 6

namespace Six

def old (x : X) : Aux X J := .inl x
def u (j : J) (i : Fin 7) : Aux X J := .inr (j,i)

def equation (t : Triple X) (j : J) : Fin 6 → Gate (Aux X J)
  | 0 => prodGate (old t.a) (u j 0) (u j 1)
  | 1 => prodGate (old t.b) (u j 1) (u j 2)
  | 2 => prodGate (u j 2) (u j 3) (u j 4)
  | 3 => prodGate (old t.a) (u j 4) (u j 5)
  | 4 => prodGate (old t.c) (u j 5) (u j 6)
  | 5 => prodGate (u j 0) (u j 3) (u j 6)

def six (S : System X I J) : Script (Aux X J) (Laws I J) where
  gate
    | .inl i => (S.gate i).rename old
    | .inr (j,k) => equation (S.rel j) j k
  branch b := old (S.branch b)

end Six

abbrev Signals (X J : Type) := Aux (Split X) (X ⊕ J)
abbrev Gates (X I J : Type) := Laws (I ⊕ X × Bool) (X ⊕ J)

def System.compile (S : System X I J) : Script (Signals X J) (Gates X I J) :=
  Six.six (Split.split S)

abbrev Axis := Option Bool
abbrev Letter := Axis × Bool

/-- The path is read from the innermost conjugation outwards. -/
def step (b : Bool) : ℕ → Letter
  | 0 => (some b,true)
  | 1 => (some b,false)
  | 2 => (none,true)
  | 3 => (none,false)
  | 4 => (some b,false)
  | 5 => (some b,true)
  | 6 => (none,false)
  | _ => (none,true)

namespace Tree

def Node (k : ℕ) := {w : List Bool // w.length ≤ k}

variable {k : ℕ}

instance : DecidableEq (Node k) := inferInstanceAs (DecidableEq {w : List Bool // w.length ≤ k})

def root (k : ℕ) : Node k := ⟨[], by simp⟩

def addHead (b : Bool) (w : Node k) : Node (k+1) :=
  ⟨b :: w.val, by simpa using w.property⟩

private def unpack : Node (k+1) → Option (Bool × Node k)
  | ⟨[],_⟩ => none
  | ⟨b :: w,h⟩ => some (b,⟨w, by simpa using h⟩)

def succEquiv (k : ℕ) : Option (Bool × Node k) ≃ Node (k+1) where
  toFun
    | none => root _
    | some (b,w) => addHead b w
  invFun := unpack
  left_inv := by rintro (_ | ⟨b,w⟩) <;> rfl
  right_inv := by rintro ⟨_ | ⟨b,w⟩,h⟩ <;> rfl

instance : Unique (Node 0) where
  default := root 0
  uniq := by rintro ⟨w,h⟩; simp at h; subst w; rfl

instance instFinite (k : ℕ) : Finite (Node k) := by
  induction k with
  | zero => infer_instance
  | succ k ih => exact Finite.of_equiv _ (succEquiv k)

instance instFintype (k : ℕ) : Fintype (Node k) := Fintype.ofFinite _

end Tree

namespace Binary
open TreeRank.Tree

inductive Base
  | p | q | a | r (b : Bool) | letter (l : Letter)
  deriving DecidableEq, Fintype

inductive Name
  | base (x : Base)
  | z | flip | neg
  | ctl (l : Letter)
  | mid (i : Axis)
  | path (b : Bool) (n : Fin 8)
  | check (b : Bool)
  deriving DecidableEq, Fintype

inductive Law
  | intersection
  | preserve (b k : Bool)
  | commute (k : Bool) (x : Base)
  | opposite
  | control (l : Letter)
  | compare (b k : Bool)
  deriving DecidableEq, Fintype

inductive Rel
  | transport (i : Axis) (k : Bool)
  | swap
  | route (b : Bool) (n : Fin 8)
  deriving DecidableEq, Fintype

def source : Axis → Base
  | none => .p
  | some _ => .q

def target : Axis → Base
  | none => .q
  | some b => .r b

def previous (b : Bool) (n : Fin 8) : Name :=
  if n.val = 0 then .flip else .path b ⟨n.val - 1, by omega⟩

def gate : Law → Gate Name
  | .intersection => ⟨.meet, .base .p, .base .q, .base .a⟩
  | .preserve b k => ⟨.pass, .base .p, .base (.letter (some b,k)), .base .p⟩
  | .commute k x => ⟨.pass, .base x, if k then .z else .flip, .base x⟩
  | .opposite => ⟨.opp, .z, .z, .neg⟩
  | .control l => ⟨.select, .z, .base (.letter l), .ctl l⟩
  | .compare b k => ⟨.select, .base .a, if k then .path b 7 else .flip, .check b⟩

def rel : Rel → Triple Name
  | .transport i true => ⟨.base (.letter (i,true)), .base (source i), .mid i⟩
  | .transport i false => ⟨.base (.letter (i,false)), .mid i, .base (target i)⟩
  | .swap => ⟨.flip, .z, .neg⟩
  | .route b n => ⟨.ctl (step b n.val), previous b n, .path b n⟩

def sys : System Name Law Rel where
  gate := gate
  branch b := .base (.r b)
  rel := rel

def script := sys.compile
def board := script.board

abbrev Twice (X : Type) := X ⊕ X
abbrev Ambient (k : ℕ) := Twice (Twice (Twice (Node k)))
abbrev Vtx := Event (Signals Name Rel) (Gates Name Law Rel)
abbrev Grp := Cell (Signals Name Rel) (Gates Name Law Rel)

/-- The graph in the Haemers convention. Its complement is the
conflict graph used in the two projective-rank conventions. -/
def graph : SimpleGraph (Vertex Vtx) := (transfer board.graph)ᶜ

def lawIncidences : Law → ℕ
  | .preserve _ _ | .commute _ _ => 8
  | .opposite => 10
  | _ => 12

end Binary

namespace Counts
open scoped Classical
open Script

def mark (p : Prop) : ℕ := if p then 1 else 0

def within (v w : Event X I) := label v = label w ∧ v ≠ w

variable [DecidableEq X] [DecidableEq I] (S : Script X I)

def rows (i : I) : ℕ :=
  ∑ t : Bool × Bool, (S.incompatible (row i t)).toFinset.card

end Counts

end TreeRank
end
