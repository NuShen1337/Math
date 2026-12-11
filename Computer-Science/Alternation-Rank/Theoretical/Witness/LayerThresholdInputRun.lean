import Theoretical.Witness.LayerThresholdInputTM

namespace NPOracle.OracleDiagonal.LayerThresholdInputTM

open Turing BinaryWord ThresholdEncoding
open ClockedTM2Budget.Machine (UniformRun)

inductive Prepared where
  | answer (yes : Bool)
  | query (q cut : Nat)

def prepare (raw : List Bool) : Prepared :=
  match readUnary raw with
  | none => .answer false
  | some (q, bits) =>
    let cut := readNat bits
    if cut = 0 then .answer true
    else if cut < 2 ^ q then .query q cut else .answer false

def ready (q cut : Nat) : Cfg :=
  cfg (some .ready) false {marks := 4 * q, revAddress := (ClockedLayerThreshold.markAddress q cut []).reverse}

private theorem follow {a b c : Cfg} {m n : Nat} (first : Segment a m b) (second : Segment b n c) : Segment a (m + n) c := by
  induction first with
  | refl _ => simpa only [Nat.zero_add] using second
  | @step a middle last ticks advance seg ih =>
    rw [Nat.add_right_comm ticks 1 n]
    exact .step advance (ih second)

private theorem start_eq (raw : List Bool) :
    initList machine raw = cfg (some .tag) true {raw := raw} := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private theorem missing_tag (raw : List Bool) (h : readUnary raw = none) :
    raw = List.replicate raw.length true := by
  induction raw with
  | nil => rfl
  | cons b raw ih =>
    cases b
    · simp [readUnary] at h
    · have tail : readUnary raw = none := by
        cases hz : readUnary raw with
        | none => rfl
        | some count => simp [readUnary, hz] at h
      have eq := congrArg (List.cons true) (ih tail)
      simpa only [List.length_cons, List.replicate_succ] using eq

/-- The original raw query is parsed by one finite machine. It rejects
a bad tag or an overflowing threshold, accepts zero, and otherwise
prepares exactly the address prefix and the required guess width. -/
theorem run_prepare (raw : List Bool) :
    ∃ spent ≤ 5 * (raw.length + 1), ∃ c, Segment (initList machine raw) spent c ∧
      match prepare raw with
      | .answer yes => c.l = none ∧ c.var.result = some yes
      | .query q cut => c = ready q cut := by
  rw [start_eq]
  cases parsed : readUnary raw with
  | none =>
    have eq := missing_tag raw parsed
    have run := run_missing raw.length {}
    rw [← eq] at run
    refine ⟨raw.length + 1, by omega, _, run, ?_⟩
    simp only [prepare, parsed]
    exact ⟨rfl, rfl⟩
  | some input =>
    obtain ⟨q, bits⟩ := input
    have raw_eq := readUnary_prefix parsed
    have rawLen : raw.length = q + 1 + bits.length := by
      rw [raw_eq]
      simp only [List.length_append, unary_length]
    let data : Tapes := {marks := 4 * q, revAddress := false :: List.replicate q true}
    let r := LayerThresholdBits.subtract q true bits.reverse
    let cut := readNat bits
    have a := run_tag q bits {}
    simp only [Nat.zero_add, List.append_nil, ← raw_eq] at a
    have b := run_reverse bits {data with width := q}
    simp only [data, List.append_nil] at b
    have c := run_subtract q true bits.reverse data
    simp only [data, List.append_nil] at c
    have first : Segment (cfg (some .tag) true {raw := raw}) (q + 1 + (bits.length + 1) + (q + 1))
        (cfg (some .check) r.borrow {data with little := r.high, digits := r.digits.reverse}) :=
      follow (follow a b) c
    have highBound : r.high.length ≤ bits.length := by
      dsimp only [r]
      rw [LayerThresholdBits.subtract_high, List.length_drop, List.length_reverse]
      omega
    have ranges : littleValue r.high = 0 ↔ cut < 2 ^ q := by
      dsimp only [cut]
      rw [readNat_little]
      exact LayerThresholdBits.high_zero_iff q true bits.reverse
    have computed : prepare raw = (if cut = 0 then .answer true else if cut < 2 ^ q then .query q cut else .answer false) := by
      simp only [prepare, parsed, cut]
    rw [computed]
    by_cases fits : cut < 2 ^ q
    · have pred := LayerThresholdBits.predecessor q bits fits
      change (r.borrow = true ↔ cut = 0) ∧
        (r.borrow = false → r.digits.reverse = List.ofFn (binaryTranscript q (cut - 1))) at pred
      have examine := run_high_zero r.borrow r.high {data with digits := r.digits.reverse} (ranges.mpr fits)
      by_cases zero : cut = 0
      · have h := pred.1.mpr zero
        rw [h] at first examine
        exact ⟨_, by omega, _, follow first examine, by simp [zero, cfg]⟩
      · have h : r.borrow = false := Bool.eq_false_of_not_eq_true (fun hb => zero (pred.1.mp hb))
        rw [h] at first examine
        simp only [Bool.false_eq_true] at examine
        have d := run_build r.digits.reverse data
        have width := LayerThresholdBits.subtract_length q true bits.reverse
        have dWidth : r.digits.reverse.length = q := by simpa only [List.length_reverse, r] using width
        rw [dWidth] at d
        have addr : (r.digits.reverse).reverse ++ data.revAddress = (ClockedLayerThreshold.markAddress q cut []).reverse := by
          rw [pred.2 h]
          simp [data, ClockedLayerThreshold.markAddress, List.reverse_append, List.reverse_cons, List.reverse_replicate,
            List.append_assoc]
        have whole := follow (follow first examine) d
        rw [addr] at whole
        exact ⟨_, by omega, ready q cut, whole, by rw [ite_eq_right zero, ite_eq_left fits]⟩
    · have nz : littleValue r.high ≠ 0 := fun h => fits (ranges.mp h)
      obtain ⟨spent, time, done, rest, stop, reply⟩ := run_high_nonzero r.borrow r.high {data with digits := r.digits.reverse} nz
      have cutNZ : cut ≠ 0 := fun zero => fits (zero ▸ Nat.two_pow_pos q)
      exact ⟨_, by omega, done, follow first rest, by simp [cutNZ, fits, stop, reply]⟩

end NPOracle.OracleDiagonal.LayerThresholdInputTM
