import Theoretical.Machines.Core.BinaryWordModel
import Theoretical.Rank.RankParserWork

namespace NPOracle.BinaryWord

theorem little_append (xs ys : List Bool) :
    littleValue (xs ++ ys) = littleValue xs + 2 ^ xs.length * littleValue ys := by
  induction xs with
  | nil => simp [littleValue]
  | cons b xs ih =>
    rw [List.cons_append, littleValue, ih, littleValue, List.length_cons, pow_succ]
    ring

theorem readNat_little (xs : List Bool) :
    ThresholdEncoding.readNat xs = littleValue xs.reverse := by
  rw [← ThresholdEncoding.readNatStream_correct]
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    simp only [ThresholdEncoding.readNatStream, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.reverse_append, List.reverse_singleton, List.singleton_append, littleValue] at ih ⊢
    rw [ih]

theorem little_bound (xs : List Bool) : littleValue xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp only [littleValue, List.length_cons, pow_succ,
      Bool.false_eq_true, ite_false, ite_true] <;> omega

private def digit (b : Bool) : Nat := if b then 1 else 0

private theorem carry_correct (a b c : Bool) :
    digit (sumBit a b c) + 2 * digit (carryBit a b c) = digit a + digit b + digit c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem split_value (a : List Bool) :
    littleValue a = 2 * littleValue a.tail + digit (a.headD false) := by
  cases a <;> rfl

theorem addDigits_value {n : Nat} {a b : List Bool} (ha : a.length ≤ n) (hb : b.length ≤ n) (carry : Bool) :
    littleValue (addDigits n carry a b) = littleValue a + littleValue b + digit carry := by
  induction n generalizing a b carry with
  | zero =>
    have ea : a = [] := List.length_eq_zero_iff.mp (by omega)
    have eb : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst a b
    cases carry <;> rfl
  | succ n ih =>
    have ha' : a.tail.length ≤ n := by simp [List.length_tail]; omega
    have hb' : b.tail.length ≤ n := by simp [List.length_tail]; omega
    have splitA := split_value a
    have splitB := split_value b
    simp only [addDigits, littleValue]
    rw [ih ha' hb']
    have h := carry_correct (a.headD false) (b.headD false) carry
    change 2 * (littleValue a.tail + littleValue b.tail + digit (carryBit _ _ _)) +
      digit (sumBit _ _ _) = _
    omega

theorem add_value (a b : List Bool) : littleValue (add a b) = littleValue a + littleValue b := by
  unfold add
  simpa only [digit, Bool.false_eq_true, ite_false, Nat.add_zero] using
    addDigits_value (Nat.le_max_left _ _) (Nat.le_max_right _ _) false

theorem addDigits_length (n : Nat) (carry : Bool) (a b : List Bool) :
    (addDigits n carry a b).length ≤ n + 1 := by
  induction n generalizing carry a b with
  | zero => cases carry <;> simp [addDigits]
  | succ n ih => simpa only [addDigits, List.length_cons, Nat.add_assoc] using Nat.succ_le_succ (ih _ _ _)

theorem add_length (a b : List Bool) : (add a b).length ≤ max a.length b.length + 1 :=
  addDigits_length _ _ _ _

theorem accumulate_value (factor acc word : List Bool) :
    littleValue (accumulate factor acc word) = littleValue acc + littleValue factor * littleValue word := by
  induction word generalizing factor acc with
  | nil => simp [accumulate, littleValue]
  | cons b word ih =>
    cases b <;> simp only [accumulate, Bool.false_eq_true, ite_false, ite_true, ih, littleValue, add_value] <;> ring

theorem accumulate_length (factor acc word : List Bool) :
    (accumulate factor acc word).length ≤ max factor.length acc.length + word.length := by
  induction word generalizing factor acc with
  | nil => simp [accumulate]
  | cons b word ih =>
    have length : (if b then add factor acc else acc).length ≤ max factor.length acc.length + 1 := by
      cases b
      · simpa using (show acc.length ≤ max factor.length acc.length + 1 by omega)
      · exact add_length factor acc
    have bound := ih (false :: factor) (if b then add factor acc else acc)
    simp only [List.length_cons] at bound
    simp only [accumulate, List.length_cons]
    omega

theorem leading_zeros (xs : List Bool) :
    ∃ zeroes core, xs = List.replicate zeroes false ++ core ∧ (core = [] ∨ ∃ tail, core = true :: tail) := by
  induction xs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons b xs ih =>
    cases b with
    | true => exact ⟨0, true :: xs, rfl, Or.inr ⟨xs, rfl⟩⟩
    | false =>
      obtain ⟨zeroes, core, hx, hc⟩ := ih
      exact ⟨zeroes + 1, core, by rw [hx, List.replicate_succ, List.cons_append], hc⟩

private theorem little_zeroes (n : Nat) : littleValue (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, littleValue, ih]

theorem readNat_skip_zeroes (n : Nat) (core : List Bool) :
    ThresholdEncoding.readNat (List.replicate n false ++ core) = littleValue core.reverse := by
  rw [readNat_little, List.reverse_append, List.reverse_replicate, little_append, little_zeroes,
    Nat.mul_zero, Nat.add_zero]

theorem nonzero_width (n : Nat) (core : List Bool)
    (hc : core = [] ∨ ∃ tail, core = true :: tail) :
    littleValue core.reverse < 2 ^ n ↔ core.length ≤ n := by
  constructor
  · intro hv
    by_contra! hn
    rcases hc with rfl | ⟨tail, rfl⟩
    · simp at hn
    · have hp : 2 ^ n ≤ 2 ^ tail.length :=
        Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hn; omega)
      simp only [List.reverse_cons, little_append, littleValue, ite_true, Nat.mul_zero, Nat.zero_add,
        Nat.mul_one, List.length_reverse] at hv
      omega
  · intro h
    have hlen : core.reverse.length ≤ n := by simpa using h
    exact (little_bound _).trans_le (Nat.pow_le_pow_right (by decide) hlen)

theorem trim_prefix (n : Nat) (core : List Bool) :
    trim (List.replicate n false ++ core) = trim core := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, trim] using ih

theorem encode_core (core : List Bool) (hc : core = [] ∨ ∃ tail, core = true :: tail) :
    ThresholdEncoding.encodeNat (ThresholdEncoding.readNat core) = core := by
  have size : (ThresholdEncoding.readNat core).size = core.length := by
    rw [readNat_little]
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr ((nonzero_width _ _ hc).mpr le_rfl)
    · exact (nonzero_width _ _ hc).mp (Nat.lt_size_self _)
  unfold ThresholdEncoding.encodeNat
  rw [size]
  change List.ofFn (binaryTranscript core.length (binaryValue core.get)) = core
  rw [encode_binaryValue, List.ofFn_get]

theorem trim_eq_encode (bits : List Bool) :
    trim bits = ThresholdEncoding.encodeNat (ThresholdEncoding.readNat bits) := by
  obtain ⟨z, core, split, good⟩ := leading_zeros bits
  rw [split, trim_prefix, readNat_skip_zeroes, ← readNat_little, encode_core core good]
  rcases good with rfl | ⟨tail, rfl⟩ <;> rfl

theorem trim_length (bits : List Bool) : (trim bits).length ≤ bits.length := by
  rw [trim_eq_encode, ThresholdEncoding.encodeNat_length, readNat_little]
  exact Nat.size_le.mpr (by simpa only [List.length_reverse] using little_bound bits.reverse)

theorem decrement_none (bits : List Bool) : decrement bits = none ↔ littleValue bits = 0 := by
  induction bits with
  | nil => simp [decrement, littleValue]
  | cons b rest ih =>
    cases b with
    | true => simp [decrement, littleValue]
    | false =>
      rw [decrement, Option.map_eq_none_iff, ih, littleValue]
      simp

theorem decrement_some {bits out : List Bool} (h : decrement bits = some out) :
    out.length = bits.length ∧ littleValue out + 1 = littleValue bits := by
  induction bits generalizing out with
  | nil => cases h
  | cons b rest ih =>
    cases b with
    | true =>
      cases h
      simp [littleValue]
    | false =>
      cases hd : decrement rest with
      | none => simp [decrement, hd] at h
      | some prev =>
        simp only [decrement, hd, Option.map_some, Option.some.injEq] at h
        subst out
        obtain ⟨hl, hv⟩ := ih hd
        simp [littleValue, hl]
        omega

end NPOracle.BinaryWord
