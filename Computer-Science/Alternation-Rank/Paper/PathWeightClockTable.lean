import Paper.ProjectionPowerClock
import Theoretical.Machines.BitOracle.BitBlockRows
import Paper.Score

namespace NPOracle.RankTruncation

open BitEmit ProjectionBucket AdaptiveSATBlocks

namespace WeightTable

variable {n : Nat}

noncomputable def step (G : SignedDAG n) : Nat → Fin n → Nat
  | 0 => fun _ => 0
  | k+1 => fun i => 1 + total (fun j => indicator (Derived G i j) (step G k j))

/-- Each round settles at least one more suffix vertex. -/
theorem settled (G : SignedDAG n) (k : Nat) (i : Fin n) (h : n - i.val ≤ k) :
    step G k i = pathWeight G i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [step,pathWeight_equation G i]
    apply congrArg (1 + ·)
    apply congrArg total
    funext j
    by_cases e : Derived G i j
    · have := derived_lt e
      rw [ih j (by omega)]
    · simp [indicator,e]

def pack (f : Fin n → Nat) : Transcript (n*n) := fun z =>
  let ij := finProdFinEquiv.symm z
  (f ij.1).testBit ij.2.val

variable {X : Type} {s : X → List Bool} {q : X → Nat} {f : ∀ x, Fin (q x) → Nat}

theorem read (hq : Counts s q) (old : Writes s (fun x => List.ofFn (pack (f x))))
    (i : ∀ x, Fin (q x)) (hi : Counts s (fun x => (i x).val)) :
    Writes s (fun x => lowBits (q x) (f x (i x))) := by
  refine (Writes.subrow (m := q) (bits := fun x => pack (f x)) hq old i hi).eq fun x => ?_
  unfold lowBits
  congr 1
  funext j
  simp [pack,readTable]

theorem write (hq : Counts s q)
    (rows : Writes (rowInput s q) (fun z => lowBits (q z.1) (f z.1 z.2))) :
    Writes s (fun x => List.ofFn (pack (f x))) := by
  let m := fun x => q x * q x
  let u := fun z : Rows m => (⟨z.1,(finProdFinEquiv.symm z.2).1⟩ : Rows q)
  have col := Counts.column s m
  have left := Counts.prodLeft (i := fun z : Rows m => z.2) col (hq.row m)
  have right := Counts.prodRight (i := fun z : Rows m => z.2) col (hq.row m)
  have src : Writes (rowInput s m) (fun z => rowInput s q (u z)) :=
    left.unary.append ((Writes.input s).row m)
  apply Writes.digits (hq.mul hq)
  exact low_digit (rows.pull u src) (fun z => (finProdFinEquiv.symm z.2).2) right

end WeightTable

end NPOracle.RankTruncation
