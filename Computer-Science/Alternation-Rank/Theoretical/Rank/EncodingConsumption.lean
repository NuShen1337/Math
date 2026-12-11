import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.ThresholdEncoding

theorem readUnary_prefix {bits suffix : List Bool} {value : Nat}
    (h : readUnary bits = some (value, suffix)) : bits = unary value ++ suffix := by
  induction bits generalizing value suffix with
  | nil => cases h
  | cons b rest ih =>
    cases b with
    | false =>
      change some (0, rest) = some (value, suffix) at h
      cases h
      rfl
    | true =>
      cases hr : readUnary rest with
      | none => simp [readUnary, hr] at h
      | some out =>
        obtain ⟨k, tail⟩ := out
        have he := ih hr
        simp only [readUnary, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [he]
        rfl

private theorem read_prefix_pair (n : Nat) :
    (∀ fuel bits p suffix, readFormula n fuel bits = some (p, suffix) → bits = encodeFormula p ++ suffix) ∧
    (∀ fuel count bits children suffix, readArguments n fuel count bits = some (children, suffix) →
      bits = (List.finRange count).flatMap (fun i => encodeFormula (children i)) ++ suffix) := by
  refine readFormula.mutual_induct
    (fun fuel bits => ∀ p suffix, readFormula n fuel bits = some (p, suffix) → bits = encodeFormula p ++ suffix)
    (fun fuel count bits => ∀ children suffix, readArguments n fuel count bits = some (children, suffix) →
      bits = (List.finRange count).flatMap (fun i => encodeFormula (children i)) ++ suffix) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro bits p suffix h
    rw [readFormula.eq_1] at h
    cases h
  · intro fuel b rest p suffix h
    rw [readFormula.eq_2] at h
    cases h
    rfl
  · intro fuel rest p suffix h
    rw [readFormula.eq_3] at h
    cases hu : readUnary rest with
    | none => simp [hu] at h
    | some out =>
      obtain ⟨k, tail⟩ := out
      by_cases hk : k < n
      · simp only [hu, bind, Option.bind_some, dite_eq_left hk] at h
        cases h
        rw [readUnary_prefix hu]
        rfl
      · simp [hu, hk] at h
  · intro fuel rest ih p suffix h
    rw [readFormula.eq_4] at h
    cases hr : readFormula n fuel rest with
    | none => simp [hr] at h
    | some out =>
      obtain ⟨child, tail⟩ := out
      simp only [hr, bind, Option.bind_some, Option.pure_def] at h
      cases h
      rw [ih _ _ hr]
      simp [encodeFormula]
  · intro fuel disjunction rest ih p suffix h
    rw [readFormula.eq_5] at h
    cases hu : readUnary rest with
    | none => simp [hu] at h
    | some out =>
      obtain ⟨arity, body⟩ := out
      cases hb : readArguments n fuel arity body with
      | none => simp [hu, hb] at h
      | some out =>
        obtain ⟨children, tail⟩ := out
        have hp := ih arity body children tail hb
        cases disjunction <;>
          simp only [hu, hb, bind, Option.bind_some, Option.pure_def, Bool.false_eq_true, ite_false,
            ite_true] at h <;>
          cases h <;>
          rw [readUnary_prefix hu, hp] <;> simp [encodeFormula, List.append_assoc]
  · intro bits fuel h₁ h₂ h₃ h₄ p suffix h
    rw [readFormula.eq_6 _ _ _ h₁ h₂ h₃ h₄] at h
    cases h
  · intro fuel bits children suffix h
    rw [readArguments.eq_1] at h
    cases h
    rfl
  · intro fuel bits count ihFormula ihArgs children suffix h
    rw [readArguments.eq_2] at h
    cases hf : readFormula n fuel bits with
    | none => simp [hf] at h
    | some head =>
      obtain ⟨p, rest⟩ := head
      cases ha : readArguments n fuel count rest with
      | none => simp [hf, ha] at h
      | some out =>
        obtain ⟨f, tail⟩ := out
        simp only [hf, ha, bind, Option.bind_some, Option.pure_def] at h
        cases h
        rw [ihFormula _ _ hf, ihArgs rest _ _ ha, List.finRange_succ]
        simp [List.flatMap_map, List.append_assoc]

theorem readFormula_prefix {n fuel : Nat} {bits suffix : List Bool} {p : UnboundedFormula (Fin n)}
    (h : readFormula n fuel bits = some (p, suffix)) : bits = encodeFormula p ++ suffix :=
  (read_prefix_pair n).1 fuel bits p suffix h

theorem readFormula_size {n fuel : Nat} {bits suffix : List Bool} {p : UnboundedFormula (Fin n)}
    (h : readFormula n fuel bits = some (p, suffix)) : p.size + suffix.length < bits.length := by
  rw [readFormula_prefix h, List.length_append]
  exact Nat.add_lt_add_right (formula_lengths p).1 _

end NPOracle.ThresholdEncoding

namespace NPOracle.ActualRankEncoding

open ThresholdEncoding (readUnary readUnary_prefix readUnary_length unary encodeFormula readFormula_prefix
  formula_lengths encodeSigns readSigns)

private theorem readFields_prefix {m : Nat} {A : Fin m → Type} (encode : (i : Fin m) → A i → List Bool)
    (read : (i : Fin m) → List Bool → Option (A i × List Bool))
    (hread : ∀ i bits p tail, read i bits = some (p, tail) → bits = encode i p ++ tail)
    {bits : List Bool} {f : (i : Fin m) → A i} {tail : List Bool}
    (h : readFields read bits = some (f, tail)) : bits = encodeFields (fun i => encode i (f i)) ++ tail := by
  induction m generalizing bits tail with
  | zero =>
    rw [readFields] at h
    cases h
    rfl
  | succ m ih =>
    rw [readFields] at h
    cases hp : read 0 bits with
    | none => simp [hp] at h
    | some head =>
      obtain ⟨p, rest⟩ := head
      cases ht : readFields (fun i => read i.succ) rest with
      | none => simp [hp, ht] at h
      | some pair =>
        obtain ⟨g, suffix⟩ := pair
        simp only [hp, ht, bind, Option.bind_some, Option.pure_def] at h
        cases h
        have he := ih (fun i => encode i.succ) (fun i => read i.succ) (fun i => hread i.succ) ht
        rw [hread _ _ _ _ hp, he]
        simp [encodeFields, List.finRange_succ, List.flatMap_map, List.append_assoc]

theorem readCircuit_prefix {n : Nat} {bits suffix : List Bool} {C : BooleanCircuit n}
    (h : readCircuit n bits = some (C, suffix)) : bits = encodeCircuit C ++ suffix := by
  unfold readCircuit at h
  cases hc : readUnary bits with
  | none => simp [hc] at h
  | some out =>
    obtain ⟨count, rest⟩ := out
    cases hw : readUnary rest with
    | none => simp [hc, hw] at h
    | some out =>
      obtain ⟨wire, afterWire⟩ := out
      by_cases hi : wire < n + count
      · cases hg : readFields (fun i : Fin count => fun code =>
          ThresholdEncoding.readFormula (n + i.val) code.length code) afterWire with
        | none => simp [hc, hw, hi, hg] at h
        | some out =>
          obtain ⟨gates, tail⟩ := out
          simp only [hc, hw, hi, hg, bind, Option.bind_some, dite_eq_left, Option.pure_def] at h
          cases h
          rw [readUnary_prefix hc, readUnary_prefix hw,
            readFields_prefix (fun _ => encodeFormula)
              (fun (i : Fin count) code => ThresholdEncoding.readFormula (n + i.val) code.length code)
              (fun _ _ _ _ => readFormula_prefix) hg]
          simp [encodeCircuit, List.append_assoc]
      · simp [hc, hw, hi] at h

theorem readCircuitFields_prefix {n : Nat} {bits tail : List Bool} {fields : (i : Fin n) → BooleanCircuit i.val}
    (h : readFields (fun i : Fin n => readCircuit i.val) bits = some (fields, tail)) :
    bits = encodeFields (fun i => encodeCircuit (fields i)) ++ tail :=
  readFields_prefix (fun _ => encodeCircuit) (fun i => readCircuit i.val)
    (fun _ _ _ _ => readCircuit_prefix) h

private theorem sum_le_flatMap {α : Type} (xs : List α) (count : α → Nat) (encode : α → List Bool)
    (h : ∀ i, count i ≤ (encode i).length) : (xs.map count).sum ≤ (xs.flatMap encode).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (h i) ih

theorem circuit_nodes_le_encoding {n : Nat} (C : BooleanCircuit n) : C.formulaNodes ≤ (encodeCircuit C).length := by
  have hf := sum_le_flatMap (List.finRange C.gateCount)
    (fun i => (C.gate i).size) (fun i => encodeFormula (C.gate i)) (fun i => (formula_lengths (C.gate i)).1.le)
  simp only [encodeCircuit, encodeFields, BooleanCircuit.formulaNodes, List.length_append]
  omega

theorem readInstance_nodes {bits : List Bool} {I : Instance} (h : readInstance bits = some I) :
    I.queries + I.outputCircuit.formulaNodes +
      ((List.finRange I.queries).map fun i => (I.localCircuit i).formulaNodes).sum ≤ bits.length := by
  cases hu : readUnary bits with
  | none => simp [readInstance, hu] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    have huLen := readUnary_length hu
    by_cases hn : 2 * (n * n) ≤ rest.length
    · cases hl : readFields (fun i : Fin n => readCircuit i.val) (rest.drop (2 * (n * n))) with
      | none => simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, Option.bind_none] at h; cases h
      | some vals =>
        obtain ⟨circuits, afterLocals⟩ := vals
        cases ho : readCircuit n afterLocals with
        | none =>
          simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, ho, Option.bind_none] at h
          cases h
        | some last =>
          obtain ⟨out, thresholdBits⟩ := last
          simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn, hl, ho, Option.pure_def,
            Option.some.injEq] at h
          subst I
          have hprefix := readFields_prefix (fun _ => encodeCircuit) (fun (i : Fin n) => readCircuit i.val)
            (fun _ _ _ _ => readCircuit_prefix) hl
          have hlen := congrArg List.length hprefix
          have houtLen := congrArg List.length (readCircuit_prefix ho)
          have hlocal := sum_le_flatMap (List.finRange n) (fun i => (circuits i).formulaNodes)
            (fun i => encodeCircuit (circuits i)) (fun i => circuit_nodes_le_encoding (circuits i))
          have houtput := circuit_nodes_le_encoding out
          simp only [List.length_drop, List.length_append, encodeFields] at hlen houtLen
          dsimp only
          omega
    · simp [readInstance, hu, hn] at h

end NPOracle.ActualRankEncoding
