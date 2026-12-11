import Theoretical.Tiling.TilingTileRowsBoundsModel
import Theoretical.Tiling.TilingTileRowsTM
import Theoretical.Tiling.TilingTileSeedBounds
import Theoretical.Tiling.TilingTilePayloadBounds

namespace NPOracle.GridTiling.TilingTileRowsTM

open ThresholdEncoding StateTransition

noncomputable section


private theorem flat_bound {α β : Type} (f : α → List β) (xs : List α) (b : Nat)
    (h : ∀ a, (f a).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length*b) b] using
      (Nat.add_le_add (h a) ih)

theorem row_stream_length {w d : Nat} (T : Instance w d) :
    (rowsFrom T 0).length ≤ d*(encodeGlobalTiling T).length := by
  simpa only [rowsFrom, List.drop_zero, List.length_finRange] using
    (flat_bound (fun tile => (TilingTilePayloadTM.row T tile).marked) (List.finRange d) (encodeGlobalTiling T).length
      (TilingTilePayloadTM.row_length_le_encoding T))

private theorem seed_bound {w d n : Nat} (hw : w ≤ n) (hd : d ≤ n) : queryCount w d ≤ 25*(n+1)^2 := by
  rw [query_count]
  calc
    10*w+6+d+4*d^2 ≤ 10*n+6+n+4*n^2 := by gcongr
    _ ≤ 25*(n+1)^2 := by ring_nf; omega

private def cycleArithmetic (bankCount seed tick push : Nat) : Nat :=
  let work := seed+tick*push
  (bankCount*(2*(seed+1))+1+1)+tick+(work+1)+(bankCount*(work+1)+1)+3

private theorem cycleArithmetic_mono (bankCount push tick seed cap : Nat) (h : seed ≤ cap) :
    cycleArithmetic bankCount seed tick push ≤ cycleArithmetic bankCount cap tick push := by
  simp only [cycleArithmetic]
  gcongr

private theorem arithmetic_bound (n bankCount push c : Nat) :
    n*cycleArithmetic bankCount (25*(n+1)^2) (c*(n+1)^7) push + (n*(2500*(n+1)^7)+1) ≤
      (10000*(bankCount+1)*(push+1)*(c+1))*(n+1)^8 := by
  simp only [cycleArithmetic]
  ring_nf
  omega

private theorem packed_clock_bound {w d n : Nat} (T : Instance w d) (tileCoefficient : Nat)
    (hw : w ≤ n) (hd : d ≤ n) (size : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7) :
    let seed := queryCount w d
    let tick := tileCoefficient*(n+1)^7
    d*cycleBound seed tick (workBound seed tick) + ((rowsFrom T 0).length+1) ≤
      rowsClockCoefficient tileCoefficient*(n+1)^8 := by
  dsimp only
  let seed := queryCount w d
  let tick := tileCoefficient*(n+1)^7
  let push := StackRunSize.machineBound TilingTilePayloadTM.machine
  let bank := bankSlots.length
  have cycle :
      cycleBound seed tick (workBound seed tick) = cycleArithmetic bank seed tick push := rfl
  rw [cycle]
  have hCycle := cycleArithmetic_mono bank push tick seed (25*(n+1)^2) (seed_bound hw hd)
  have hRows : (rowsFrom T 0).length ≤ n*(2500*(n+1)^7) :=
    (row_stream_length T).trans (Nat.mul_le_mul hd size)
  have hTotal := Nat.add_le_add (Nat.mul_le_mul hd hCycle) (Nat.succ_le_succ hRows)
  exact hTotal.trans (arithmetic_bound n bank push tileCoefficient)

private theorem widen_clock {δ β : Type} {step : δ → Option δ} {x : δ} {short long : Nat}
    (output : δ → β) {intermediate expected : β}
    (run : ∃ y, Nonempty (EvalsToInTime step x (some y) short) ∧ step y = none ∧ output y = intermediate)
    (bound : short ≤ long) (result : intermediate = expected) :
    ∃ y, Nonempty (EvalsToInTime step x (some y) long) ∧ step y = none ∧ output y = expected := by
  obtain ⟨y, ⟨run⟩, stop, out⟩ := run
  exact ⟨y, ⟨⟨run.toEvalsTo, run.steps_le_m.trans bound⟩⟩, stop, out.trans result⟩

/-- The complete row loop, including its final reversal, has a polynomial
clock from the prepared first template and a seventh-degree tile clock. -/
theorem run_tile_rows_polynomial {w d n : Nat} (T : Instance w d) (words : TilingLegalTM.Bound → List Bool)
    (hlen : ∀ k, (words k).length = w) (hs : readNat (words .side) = T.side)
    (hp : readNat (words .previous) = T.side-1) (hone : 0 < w → readNat (words .one) = 1)
    (hw : w ≤ n) (hd : d ≤ n) (size : (encodeGlobalTiling T).length ≤ 2500*(n+1)^7)
    (tileCoefficient : Nat)
    (tick : ∀ tile, TilingTilePayloadTM.timeBound T tile ≤ tileCoefficient * (n+1)^7) :
    ∃ stopped, Nonempty (EvalsToInTime machine.step (start T (firstTile T) words) (some stopped)
          (rowsClockCoefficient tileCoefficient*(n+1)^8)) ∧ machine.step stopped = none ∧
      stopped.stk .output = (TilingRecordFrameTM.formulaRows T).flatMap TilingRecordFrameTM.Row.marked :=
  widen_clock (fun c : Cfg => c.stk .output)
    (run_tile_rows T words hlen hs hp hone (queryCount w d) (tileCoefficient * (n+1)^7)
      (fun tile => TilingTilePayloadTM.start_tape_length T tile words hlen) tick)
    (packed_clock_bound T tileCoefficient hw hd size) (rowsFrom_zero T)

end

end NPOracle.GridTiling.TilingTileRowsTM
