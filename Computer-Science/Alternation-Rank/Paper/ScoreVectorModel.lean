import Paper.ScoreBatchModel
import Theoretical.Machines.Core.WordBatchModel

namespace NPOracle.ScoreBatch

open BitEmit BitOracleTime RawSATBatch AdaptiveSATBlocks

abbrev VectorFamily (u c n l : Polynomial Nat) :=
  (w : List Bool) → Fin (u.eval w.length) → Transcript (c.eval w.length) →
    Instance (n.eval w.length) (l.eval w.length)

variable {u c n l : Polynomial Nat} (D : VectorFamily u c n l)

def VectorClocked : Prop :=
  ∀ {X : Type} {s : X → List Bool} (w : X → List Bool)
    (j : ∀ x, Fin (u.eval (w x).length)) (t : ∀ x, Transcript (c.eval (w x).length))
    (i : ∀ x, Fin (n.eval (w x).length)) (y : ∀ x, Transcript (l.eval (w x).length)),
    Writes s w → Counts s (fun x => (j x).val) → Writes s (fun x => List.ofFn (t x)) →
    Counts s (fun x => (i x).val) → Writes s (fun x => List.ofFn (y x)) →
    Checks s (fun x => (D (w x) (j x) (t x)).eligible (i x) (y x)) ∧
    Tests s (fun x => (D (w x) (j x) (t x)).out (y x))

def vectorWord {d m : Nat} (r : Fin d → Transcript (m*3)) :=
  (List.finRange d).flatMap fun j => [found (r j) false,found (r j) true]

end NPOracle.ScoreBatch

namespace NPOracle.RankTruncation.Vector

open BitEmit RawSATBatch BitOracleTime AdaptiveSATBlocks ThresholdEncoding
  TodaExistential.Timed BatchAdvice Polynomial

variable (c d p : Polynomial Nat)

abbrev Positions := Rows (fun a : Sample c.eval => d.eval a.1.length)

def input := rowInput (seed c.eval) (fun a => d.eval a.1.length)

def ask (w : List Bool) (t : Transcript (c.eval w.length))
    (i : Fin (d.eval w.length * p.eval w.length)) : List Bool :=
  let z := finProdFinEquiv.symm i
  unary z.2.val ++ (unary z.1.val ++ seed c.eval ⟨w,t⟩)

variable (D : Positions c d → Program)

def finish (w : List Bool) (t : Transcript (c.eval w.length))
    (a : Transcript (d.eval w.length * p.eval w.length)) : List Bool :=
  List.ofFn fun i : Fin (d.eval w.length) =>
    Bool.xor (D ⟨⟨w,t⟩,i⟩).bottom (countBits (readTable a i) % 2 == 1)

end NPOracle.RankTruncation.Vector
