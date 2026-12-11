import Theoretical.Tiling.TilingBinaryClockInputModel
import Theoretical.Tiling.TilingDeterministicTrack
import Theoretical.Tiling.TilingInput

namespace NPOracle.GridTiling.TapeMachine.BinaryClock

private inductive Canonical : List Bool → Prop where
  | empty : Canonical []
  | high {tail : List Bool} (valid : Canonical tail) : Canonical (true :: tail)
  | low {tail : List Bool} (valid : Canonical tail) (filled : tail ≠ []) : Canonical (false :: tail)

private theorem canonical_payload (bits : List Bool) : Canonical (bits ++ [true]) := by
  induction bits with
  | nil => exact .high .empty
  | cons b rest ih =>
    cases b
    · exact .low ih (by simp)
    · exact .high ih

private theorem canonical_increment {bits : List Bool} (valid : Canonical bits) : Canonical (increment bits) := by
  induction valid with
  | empty => exact .high .empty
  | low valid filled ih => exact .high valid
  | @high tail valid ih =>
    refine .low ih ?_
    cases tail with
    | nil => simp [increment]
    | cons b rest => cases b <;> simp [increment]

private theorem digits_canonical (k : Nat) : Canonical (digitsAfter k) := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact canonical_increment ih

private theorem canonical_positive {bits : List Bool} (h : Canonical bits) (nonempty : bits ≠ []) :
    0 < value bits := by
  induction h with
  | empty => contradiction
  | high valid ih => simp [value]
  | low valid filled ih => simpa [value] using ih filled

private theorem canonical_tail {b : Bool} {bits : List Bool} (h : Canonical (b :: bits)) :
    Canonical bits := by
  cases h <;> assumption

private theorem canonical_eq_of_value (a b : List Bool) (ha : Canonical a) (hb : Canonical b)
    (equals : value a = value b) : a = b := by
  induction a generalizing b with
  | nil =>
    by_contra nonempty
    have pos := canonical_positive hb (Ne.symm nonempty)
    exact (Nat.ne_of_gt pos) equals.symm
  | cons x xs ih =>
    cases b with
    | nil =>
      have pos := canonical_positive ha (List.cons_ne_nil _ _)
      exact False.elim ((Nat.ne_of_gt pos) equals)
    | cons y ys =>
      have low : x = y := by cases x <;> cases y <;> simp [value] at equals ⊢ <;> omega
      subst y
      have high : value xs = value ys := by simp only [value] at equals; omega
      exact congrArg (x :: ·) (ih ys (canonical_tail ha) (canonical_tail hb) high)

theorem counter_digits_payload (bits : List Bool) : digitsAfter (payloadNumber bits) = bits ++ [true] :=
  canonical_eq_of_value _ _ (digits_canonical _) (canonical_payload bits) (digitsAfter_value _)

theorem payload_number_formula (bits : List Bool) :
    payloadNumber bits = 2 ^ bits.length + value bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    change b.toNat + 2 * payloadNumber rest = 2 ^ (rest.length + 1) + (b.toNat + 2 * value rest)
    rw [ih, Nat.pow_succ]
    omega

theorem payload_time_formula (bits : List Bool) :
    payloadTime bits + 2 * ones (bits ++ [true]) = 4 * (2 ^ bits.length + value bits) + 1 := by
  have measured := elapsed_formula (payloadNumber bits)
  rw [counter_digits_payload] at measured
  have output := payload_number_formula bits
  unfold payloadTime
  omega

private theorem value_lt_pow (bits : List Bool) : value bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    simp only [value, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem payload_time_bounds (bits : List Bool) :
    2 * (2 ^ bits.length) + 1 ≤ payloadTime bits ∧
      payloadTime bits + 3 < 2 ^ (bits.length + 4) := by
  have measured := elapsed_bounds (payloadNumber bits)
  rw [payload_number_formula] at measured
  have digits := value_lt_pow bits
  have positive : 0 < 2 ^ bits.length := Nat.pow_pos (by decide)
  simp only [payloadTime, payload_number_formula, Nat.pow_add]
  change 2 * (2 ^ bits.length) + 1 ≤ elapsed (2 ^ bits.length + value bits) ∧
    elapsed (2 ^ bits.length + value bits) + 3 < 2 ^ bits.length * 16
  omega

theorem counter_square_payload {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (bits : List Bool) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let n := payloadTime bits
    FullTiling (trackInput allowed second (blankStartAcceptEnd .blank .start accepts)
      (copyAtBottom transfer start) code n).grid ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (fun i => transfer (tapeSymbol (bits ++ [true]) i.val)) start ∧
      accepts (up (Fin.last n)).control = true := by
  dsimp only [payloadTime]
  have h := counter_square_acceptance (payloadNumber bits) second start transfer accepts code
  dsimp only at h
  rw [counter_digits_payload] at h
  exact h

theorem payload_tiling_word_iff {R A : Type} [DecidableEq R] [DecidableEq A] [Fintype R] [Fintype A]
    (bits : List Bool) (second : R → A → Instruction R A → Bool) (start : R)
    (transfer : Symbol → A) (accepts : R → Bool)
    (code : TrackTile Control Symbol R A ≃ Fin (Fintype.card (TrackTile Control Symbol R A))) :
    let n := payloadTime bits
    TilingLanguage (payloadTilingWord bits second start transfer accepts code) ↔
    ∃ up : Fin (n + 1) → Config R A n,
      Run (fun q s a => second q s a = true) up ∧
      up 0 = startConfig (fun i => transfer (tapeSymbol (bits ++ [true]) i.val)) start ∧
      accepts (up (Fin.last n)).control = true := by
  dsimp only [TilingLanguage, payloadTilingWord]
  simp only [readTilingInput_encode, Option.some.injEq, exists_eq_left']
  exact counter_square_payload bits second start transfer accepts code

end NPOracle.GridTiling.TapeMachine.BinaryClock
