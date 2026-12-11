import Statement
import Mathlib.Logic.Function.Basic

namespace NPOracle

def bitChange (b c : Bool) : Nat := if b = c then 0 else 1

/-- A finite path with the number of changes of a designated Boolean observation. -/
inductive ChangePath {X : Type} (step : X → X → Prop) (output : X → Bool) :
    X → X → Nat → Prop where
  | nil (x : X) : ChangePath step output x x 0
  | snoc {x y z k} : ChangePath step output x y k → step y z →
      ChangePath step output x z (k + bitChange (output y) (output z))

namespace ComponentGrid

abbrev Point (I : Type) := I → Nat

def parity {I : Type} (g : (I → Bool) → Bool) (c : Point I) : Bool :=
  g (fun i => c i % 2 == 1)

def Advance {I : Type} [DecidableEq I] (c d : Point I) : Prop :=
  ∃ i, d = Function.update c i (c i + 1)

def IsGridValue {I : Type} [DecidableEq I] (g : (I → Bool) → Bool)
    (c : Point I) (k : Nat) : Prop :=
  ChangePath Advance (parity g) (fun _ => 0) c k ∧
    ∀ l, ChangePath Advance (parity g) (fun _ => 0) c l → l ≤ k

end ComponentGrid

/-- The local tables of a disjoint union factor into one table family per
component. Each component contributes exactly one designated output bit. -/
abbrev ComponentState {I : Type} {n : I → Nat} (G : ∀ i, SignedDAG (n i)) :=
  ∀ i, CompatibleSystem (G i)

def componentBelow {I : Type} {n : I → Nat} {G : ∀ i, SignedDAG (n i)}
    (x y : ComponentState G) : Prop :=
  ∀ i, Below (x i).table (y i).table

noncomputable def componentOutput {I : Type} {n : I → Nat} {G : ∀ i, SignedDAG (n i)}
    (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (s : ComponentState G) : Bool :=
  g (fun i => run (s i).table (vertex i))

def componentBottom {I : Type} {n : I → Nat} (G : ∀ i, SignedDAG (n i)) : ComponentState G :=
  fun _ => ⟨bottomSystem _, fun _ _ _ _ h => h.elim⟩

def ComponentRankAtLeast {I : Type} {n : I → Nat} (G : ∀ i, SignedDAG (n i))
    (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (k : Nat) : Prop :=
  ∃ s : Fin (k + 1) → ComponentState G,
    s 0 = componentBottom G ∧
    (∀ i j, i ≤ j → componentBelow (s i) (s j)) ∧
    ∀ i : Fin k, componentOutput vertex g (s i.castSucc) ≠ componentOutput vertex g (s i.succ)

def IsComponentRank {I : Type} {n : I → Nat} (G : ∀ i, SignedDAG (n i))
    (vertex : ∀ i, Fin (n i)) (g : (I → Bool) → Bool) (k : Nat) : Prop :=
  ComponentRankAtLeast G vertex g k ∧ ∀ l, ComponentRankAtLeast G vertex g l → l ≤ k

end NPOracle
