import Theoretical.Hierarchy.Toda.TodaBatchModel
import Theoretical.Machines.BitOracle.BitWriterIndexModel
import Theoretical.Hierarchy.Advice.AdaptiveSATBlocksModel

namespace NPOracle.TodaExistential.Timed

open BitEmit SATQueryCertificate RawSATBatch BitOracleTime

/-- A restricted second-level oracle test. Given the two quantifier
blocks the machine issues a single batch and reads the replies once. -/
structure ShiftBatch where
  first : Nat → Nat
  second : Nat → Nat
  count : Nat → Nat
  ask : (w : List Bool) → Transcript (first w.length) → Transcript (second w.length) →
    Fin (count w.length) → List Bool
  read : (n : Nat) → Bool → Transcript (count n) → Bool

namespace ShiftBatch

variable (B : ShiftBatch)

abbrev Input := Σ w : List Bool, Transcript (B.first w.length) × Transcript (B.second w.length)
abbrev Output := Σ w : List Bool, Bool × Transcript (B.count w.length)

def request (x : B.Input) := frame x.1 (frame (List.ofFn x.2.1) (List.ofFn x.2.2))
def reply (x : B.Output) := frame x.1 (x.2.1 :: List.ofFn x.2.2)
def num (x : B.Input) := B.count x.1.length

def Clocked : Prop :=
  Counts (id : List Bool → List Bool) (fun w => B.first w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => B.second w.length) ∧
  Counts (id : List Bool → List Bool) (fun w => B.count w.length) ∧
  Writes (rowInput B.request B.num) (fun z => B.ask z.1.1 z.1.2.1 z.1.2.2 z.2) ∧
  Tests B.reply (fun z => B.read z.1.length z.2.1 z.2.2)

def Both (O L : List Bool → Prop) : Prop :=
  ∀ (w : List Bool) (b : Bool), b = characteristic L w ↔
    ∃ x, ∀ y, B.read w.length b (fun i => characteristic O (B.ask w x y i)) = true

open AdaptiveSATBlocks

def layout (d : Nat) : Layout := ⟨d,0,0⟩

abbrev trials (d : Nat) := 2 * (d+100)
abbrev span (d : Nat) := trials d * d
abbrev rows (d : Nat) := span d + 1

def offset {d : Nat} (x : Transcript (rows d * span d)) (y : Transcript (span d))
    (i : Fin (rows d)) (j : Fin (trials d)) : Transcript d :=
  fun k => Bool.xor (readTable y j k) (readTable (readTable x i) j k)

def decision (d : Nat) (b : Bool) (r : Transcript (rows d * trials d)) : Bool :=
  decide (∃ i : Fin (rows d), d+100 < ∑ j : Fin (trials d),
    if readTable r i j == b then 1 else 0)

noncomputable def reduce (G : Generator) (p : Polynomial Nat) : ShiftBatch where
  first n := (layout (p.eval n)).firstSize
  second n := span (p.eval n)
  count n := rows (p.eval n) * trials (p.eval n)
  ask w x y i :=
    let slot : Fin (rows (p.eval w.length)) × Fin (trials (p.eval w.length)) := finProdFinEquiv.symm i
    G.generate (beforeInput w (offset x y slot.1 slot.2))
  read n := decision (p.eval n)

end ShiftBatch

end NPOracle.TodaExistential.Timed
