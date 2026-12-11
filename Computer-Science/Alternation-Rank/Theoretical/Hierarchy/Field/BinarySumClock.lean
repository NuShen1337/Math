import Paper.ProjectionProduct
import Theoretical.Machines.BitOracle.BitWriterFold

namespace NPOracle.ProjectionBucket

open BitEmit

/-- Fixed-width binary summation retains the low bits even when the sum
exceeds the word width. An empty family contributes zero. -/
theorem total_writer {X : Type} {s : X → List Bool} {n k : X → Nat}
    (hn : Counts s n) (hk : Counts s k) (f : ∀ x, Fin (k x) → Nat)
    (hf : Writes (rowInput s k) (fun z => lowBits (n z.1) (f z.1 z.2))) :
    Writes s (fun x => lowBits (n x) (total (f x))) := by
  have fold := Writes.foldRight (V := fun _ => Nat) hk (fun x => lowBits (n x))
    (fun _ _ _ => by simp [lowBits]) (fun _ => Nat.add) (fun _ => 0) f
    (zero_writer hn) hf (fun _ _ _ src left right =>
      sum_writer (hn.pull Sigma.fst src) left right)
  refine fold.eq fun x => ?_
  rw [total,← List.ofFn_eq_map]
  rfl

end NPOracle.ProjectionBucket
