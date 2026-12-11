import Theoretical.Hierarchy.Toda.TodaWordModel
import Theoretical.Hierarchy.Toda.TodaPrefixQueryResources

namespace NPOracle.TodaExistential.Word

open Quantifiers ThresholdEncoding BinaryResidue Polynomial

private theorem header_roundtrip (qs : Quantifiers) (tail : List Bool) :
    parseHeader (depth qs) (header qs ++ tail) = some (qs, tail) := by
  induction qs with
  | done => rfl
  | existsBits n rest ih | forallBits n rest ih =>
    simp only [depth, Nat.add_comm 1, header, List.cons_append, List.append_assoc,
      parseHeader, readUnary_encode, bind, Option.bind_some, ih]
    rfl

private theorem header_consumed {d : Nat} {word tail : List Bool} {qs : Quantifiers}
    (h : parseHeader d word = some (qs, tail)) : depth qs = d ∧ word = header qs ++ tail := by
  induction d generalizing word qs with
  | zero =>
    rw [parseHeader] at h
    cases h
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    cases word with
    | nil => cases h
    | cons tag bits =>
      cases hu : readUnary bits with
      | none => simp [parseHeader, hu] at h
      | some u =>
        obtain ⟨n, rest⟩ := u
        cases hr : parseHeader d rest with
        | none => simp [parseHeader, hu, hr] at h
        | some r =>
          obtain ⟨sub, suffix⟩ := r
          simp only [parseHeader, hu, hr, bind, Option.bind_some, Option.pure_def] at h
          cases h
          obtain ⟨hd, he⟩ := ih hr
          cases tag <;> simp [depth, hd, header, readUnary_prefix hu, he, Nat.add_comm]

@[simp] theorem parse_encode (I : Instance) : parse (depth I.qs) (encode I) = some I := by
  have h := readFormula_encode I.body _ (formula_lengths I.body).1 []
  rw [List.append_nil] at h
  simp [parse, encode, header_roundtrip, h]

theorem parse_exact {d : Nat} {word : List Bool} {I : Instance} (h : parse d word = some I) :
    depth I.qs = d ∧ word = encode I := by
  cases hh : parseHeader d word with
  | none => simp [parse, hh] at h
  | some hd =>
    obtain ⟨qs, bits⟩ := hd
    cases hp : readFormula (order qs).width bits.length bits with
    | none => simp [parse, hh, hp] at h
    | some out =>
      obtain ⟨body, rest⟩ := out
      cases rest with
      | cons => simp [parse, hh, hp] at h
      | nil =>
        simp [parse, hh, hp] at h
        subst I
        obtain ⟨he, hw⟩ := header_consumed hh
        exact ⟨he, by simp [encode, hw, readFormula_prefix hp]⟩

theorem truth_encode (I : Instance) :
    truth (depth I.qs) (encode I) = trueFor I.qs (matrix I.qs I.form) := by
  rw [truth, parse_encode]

private theorem header_size (qs : Quantifiers) : maxWidth qs ≤ (header qs).length := by
  induction qs with
  | done => exact le_rfl
  | existsBits n rest ih | forallBits n rest ih =>
    simp only [maxWidth, header, List.length_cons, List.length_append, unary_length]
    omega

theorem input_bounds {d : Nat} {word : List Bool} {I : Instance} (h : parse d word = some I) :
    depth I.qs = d ∧ maxWidth I.qs ≤ word.length ∧ I.form.size ≤ word.length := by
  obtain ⟨hd, rfl⟩ := parse_exact h
  have hh := header_size I.qs
  have hp := (formula_lengths I.body).1
  simp only [encode, List.length_append, Instance.form, UnboundedFormula.rename_inputs_size]
  exact ⟨hd, by omega, by omega⟩

theorem tape_polynomial (N d : Nat) : tapeSize N d = (coinPolynomial d).eval N := by
  induction d with
  | zero => simp [tapeSize, coinPolynomial]
  | succ d ih =>
    simp only [tapeSize, coinPolynomial, ih, rounds, eval_add, eval_mul, eval_one, eval_X, eval_ofNat]

private theorem tape_eq (N d : Nat) : tapeSize N d = coinBudget N d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tapeSize, coinBudget, ih]

theorem coins_sufficient {d : Nat} {word : List Bool} {I : Instance} (h : parse d word = some I) :
    (coinOrder I.qs).width ≤ tapeSize word.length d := by
  obtain ⟨hd, hn, _⟩ := input_bounds h
  rw [← coin_order_card, tape_eq, ← hd]
  exact coin_width_at_depth _ _ hn

@[simp] theorem no_query_parity : wordCircuitParity noQuery = false := by
  rw [noQuery, wordCircuitParity, read_parity_circuit_encode]
  change circuitParity (BooleanCircuit.constant 0 false) = false
  simp [circuitParity, indicator]

theorem reduce_valid {cap : Nat} (d : Nat) (word : List Bool) (coins : Transcript cap) :
    ∃ C, readParityCircuit (reduce d word coins) = some C := by
  unfold reduce
  split
  · exact ⟨_, read_parity_circuit_encode _⟩
  · split <;> exact ⟨_, read_parity_circuit_encode _⟩

theorem malformed_reject {d cap : Nat} {word : List Bool} (h : parse d word = none) (coins : Transcript cap) :
    wordCircuitParity (reduce d word coins) = false := by
  simp only [reduce, h, no_query_parity]

theorem reduce_length (d : Nat) : ∃ bound : Polynomial Nat, ∀ (word : List Bool) (cap : Nat)
    (coins : Transcript cap), (reduce d word coins).length ≤ bound.eval word.length := by
  obtain ⟨_, _, l, hl⟩ := prefix_query_resources d
  refine ⟨l + C noQuery.length, fun word cap coins => ?_⟩
  rw [eval_add, eval_C]
  unfold reduce
  split
  · exact Nat.le_add_left _ _
  · rename_i I hi
    split
    · obtain ⟨hd, hn, hp⟩ := input_bounds hi
      exact ((hl I.qs I.form _ hd hn hp).2.2 _).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem reduce_error {cap : Nat} (d : Nat) (word : List Bool) (h : tapeSize word.length d ≤ cap) :
    3 * eventCount (Transcript cap) (fun coins => wordCircuitParity (reduce d word coins) ≠ truth d word) ≤
      Fintype.card (Transcript cap) := by
  cases hi : parse d word with
  | none =>
    simp [truth, hi, malformed_reject hi, eventCount]
  | some I =>
    have hc := (coins_sufficient hi).trans h
    simp only [reduce, truth, hi, dite_eq_left hc]
    exact RandomQuery.prefix_bound hc _ 3 (prefix_query_error I.qs I.form)

end NPOracle.TodaExistential.Word
