import Theoretical.Rank.RankBatchModel
import Theoretical.Hierarchy.Toda.TodaBatchModel

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

structure Instance (n l : Nat) where
  certified : Transcript l → Prop
  score : Transcript l → Nat
  out : Transcript l → Bool
  cut : Fin n → Nat

namespace Instance

variable {n l : Nat} (D : Instance n l)

def eligible (i : Fin n) (y : Transcript l) := D.certified y ∧ D.cut i ≤ D.score y

def separates (b : Bool) := ∃ i, (∃ y, D.eligible i y) ∧ ∀ y, D.eligible i y → D.out y = b

def maximum (b : Bool) := ∃ y, D.certified y ∧ D.out y = b ∧
  ∀ z, D.certified z → D.score z ≤ D.score y

def test (i : Fin n) (j : Fin 3) (y : Transcript l) :=
  D.eligible i y ∧ (j.val = 0 ∨ D.out y = decide (j.val = 2))

noncomputable def replies (a : Fin (n*3)) : Bool :=
  let z : Fin n × Fin 3 := finProdFinEquiv.symm a
  @decide (∃ y, D.test z.1 z.2 y) (Classical.propDecidable _)

end Instance

def uniqueAt {n : Nat} (r : Transcript (n*3)) (i : Fin n) (b : Bool) : Bool :=
  readTable r i (0 : Fin 3) && readTable r i (if b then (2 : Fin 3) else 1) &&
    !(readTable r i (if b then (1 : Fin 3) else 2))

def found {n : Nat} (r : Transcript (n*3)) (b : Bool) := decide (∃ i, uniqueAt r i b = true)

def decode {n : Nat} (r : Transcript (n*3)) : Option Bool :=
  if found r true then some true else if found r false then some false else none

abbrev Family (c n l : Polynomial Nat) :=
  (w : List Bool) → Transcript (c.eval w.length) → Instance (n.eval w.length) (l.eval w.length)

variable {c n l : Polynomial Nat} (D : Family c n l)

def Clocked : Prop :=
  ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
    (t : ∀ x, Transcript (c.eval (w x).length))
    (i : ∀ x, Fin (n.eval (w x).length)) (y : ∀ x, Transcript (l.eval (w x).length)),
    Writes s w → Writes s (fun x => List.ofFn (t x)) → Counts s (fun x => (i x).val) →
    Writes s (fun x => List.ofFn (y x)) →
    Checks s (fun x => (D (w x) (t x)).eligible (i x) (y x)) ∧
    Tests s (fun x => (D (w x) (t x)).out (y x))

end NPOracle.ScoreBatch
