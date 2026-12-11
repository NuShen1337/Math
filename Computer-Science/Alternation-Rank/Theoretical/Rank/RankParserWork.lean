import Theoretical.Rank.RankParserWorkModel
import Theoretical.Rank.EncodingConsumption
import Paper.CompleteNegative
import Theoretical.Rank.ActualRankWork
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NPOracle.ThresholdEncoding

theorem unary_parser_work (bits : List Bool) :
    (readUnaryWithWork bits).1 = readUnary bits ∧
    (readUnaryWithWork bits).2 + ((readUnaryWithWork bits).1.map (·.2.length)).getD 0 = bits.length := by
  induction bits with
  | nil => simp [readUnaryWithWork, readUnary]
  | cons b tail ih =>
    cases b with
    | false => simp [readUnaryWithWork, readUnary, Nat.add_comm]
    | true =>
      generalize e : readUnaryWithWork tail = measured
      obtain ⟨answer, work⟩ := measured
      rw [e] at ih
      obtain ⟨he, hc⟩ := ih
      cases answer with
      | none =>
        simp only [readUnaryWithWork, readUnary, e, ← he, Option.map_none,
          Option.getD_none, List.length_cons, Nat.add_zero] at hc ⊢
        exact ⟨by trivial, by omega⟩
      | some pair =>
        obtain ⟨value, rest⟩ := pair
        simp only [readUnaryWithWork, e, readUnary, ← he, Option.map_some, Option.getD_some,
          List.length_cons] at hc ⊢
        exact ⟨by trivial, by omega⟩

private def formulaBudget {α : Type} (length : Nat) (answer : Option (α × List Bool) × Nat) : Prop :=
  match answer with
  | (none, work) => work ≤ 2 * length + 4
  | (some (_, tail), work) => work + 2 * tail.length + 1 ≤ 2 * length

private def argumentBudget {α : Type} (length : Nat) (answer : Option (α × List Bool) × Nat) : Prop :=
  match answer with
  | (none, work) => work ≤ 2 * length + 5
  | (some (_, tail), work) => work + 2 * tail.length ≤ 2 * length + 1

private theorem parser_work_pair (n : Nat) :
    (∀ fuel bits, (readFormulaWithWork n fuel bits).1 = readFormula n fuel bits ∧
      formulaBudget bits.length (readFormulaWithWork n fuel bits)) ∧
    (∀ fuel count bits, (readArgumentsWithWork n fuel count bits).1 = readArguments n fuel count bits ∧
      argumentBudget bits.length (readArgumentsWithWork n fuel count bits)) := by
  refine readFormula.mutual_induct
    (fun fuel bits => (readFormulaWithWork n fuel bits).1 = readFormula n fuel bits ∧
      formulaBudget bits.length (readFormulaWithWork n fuel bits))
    (fun fuel count bits => (readArgumentsWithWork n fuel count bits).1 = readArguments n fuel count bits ∧
      argumentBudget bits.length (readArgumentsWithWork n fuel count bits)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro bits
    rw [readFormulaWithWork.eq_1, readFormula.eq_1]
    exact ⟨rfl, by simp [formulaBudget]⟩
  · intro fuel b rest
    simp only [readFormulaWithWork.eq_2, readFormula.eq_2, formulaBudget, List.length_cons]
    exact ⟨by trivial, by omega⟩
  · intro fuel rest
    generalize hu : readUnaryWithWork rest = measured
    obtain ⟨answer, work⟩ := measured
    have ⟨he, hc⟩ := unary_parser_work rest
    rw [hu] at he hc
    cases answer with
    | none =>
      simp only [readFormulaWithWork.eq_3, readFormula.eq_3, hu, ← he, Option.bind_none,
        formulaBudget, List.length_cons]
      exact ⟨by trivial, by simpa using (show 4 + work ≤ 2 * (rest.length + 1 + 1 + 1) + 4 by
        simp at hc; omega)⟩
    | some pair =>
      obtain ⟨i, tail⟩ := pair
      simp only [Option.map_some, Option.getD_some] at hc
      by_cases h : i < n
      · simp only [readFormulaWithWork.eq_3, readFormula.eq_3, hu, ← he, bind,
          Option.bind_some, dite_eq_left h, formulaBudget, List.length_cons]
        exact ⟨by trivial, by omega⟩
      · simp only [readFormulaWithWork.eq_3, readFormula.eq_3, hu, ← he, bind,
          Option.bind_some, dite_eq_right h, formulaBudget, List.length_cons]
        exact ⟨by trivial, by omega⟩
  · intro fuel rest ih
    generalize hr : readFormulaWithWork n fuel rest = measured
    obtain ⟨answer, work⟩ := measured
    rw [hr] at ih
    obtain ⟨he, hc⟩ := ih
    cases answer <;>
      simp only [readFormulaWithWork.eq_4, readFormula.eq_4, hr, ← he, Option.map_none,
        Option.map_some, bind, Option.bind_none, Option.bind_some, Option.pure_def,
        formulaBudget, List.length_cons] at hc ⊢ <;>
      exact ⟨by trivial, by omega⟩
  · intro fuel disjunction rest ih
    generalize hu : readUnaryWithWork rest = measured
    obtain ⟨arity, work⟩ := measured
    have ⟨he, hc⟩ := unary_parser_work rest
    rw [hu] at he hc
    cases arity with
    | none =>
      simp only [Option.map_none, Option.getD_none, Nat.add_zero] at hc
      simp only [readFormulaWithWork.eq_5, readFormula.eq_5, hu, ← he, bind, Option.bind_none,
        formulaBudget, List.length_cons]
      exact ⟨by trivial, by omega⟩
    | some pair =>
      obtain ⟨count, body⟩ := pair
      generalize ha : readArgumentsWithWork n fuel count body = measured
      obtain ⟨children, workChildren⟩ := measured
      obtain ⟨hf, hw⟩ := ih count body
      rw [ha] at hf hw
      simp only [Option.map_some, Option.getD_some] at hc
      cases children <;>
        simp only [readFormulaWithWork.eq_5, readFormula.eq_5, hu, ha, ← he, ← hf, bind,
          Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.pure_def,
          formulaBudget, argumentBudget, List.length_cons] at hw ⊢ <;>
        exact ⟨by trivial, by omega⟩
  · intro bits fuel h₁ h₂ h₃ h₄
    rw [readFormulaWithWork.eq_6 _ _ _ h₁ h₂ h₃ h₄, readFormula.eq_6 _ _ _ h₁ h₂ h₃ h₄]
    exact ⟨rfl, by simp [formulaBudget]⟩
  · intro fuel bits
    simp [readArgumentsWithWork, readArguments, argumentBudget, Nat.add_comm]
  · intro fuel bits count ihHead ihTail
    generalize hh : readFormulaWithWork n fuel bits = measured
    obtain ⟨head, workHead⟩ := measured
    rw [hh] at ihHead
    obtain ⟨he, hc⟩ := ihHead
    cases head with
    | none =>
      simp only [readArgumentsWithWork.eq_2, readArguments.eq_2, hh, ← he, bind,
        Option.bind_none, argumentBudget, formulaBudget] at hc ⊢
      exact ⟨by trivial, by omega⟩
    | some pair =>
      obtain ⟨formula, rest⟩ := pair
      generalize ht : readArgumentsWithWork n fuel count rest = measured
      obtain ⟨tail, workTail⟩ := measured
      obtain ⟨ha, hb⟩ := ihTail rest
      rw [ht] at ha hb
      simp only [formulaBudget] at hc
      cases tail <;>
        simp only [readArgumentsWithWork.eq_2, readArguments.eq_2, hh, ht, ← he, ← ha,
          bind, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.pure_def,
          argumentBudget] at hb ⊢ <;>
        exact ⟨by trivial, by omega⟩

theorem formula_parser_work (n fuel : Nat) (bits : List Bool) :
    (readFormulaWithWork n fuel bits).1 = readFormula n fuel bits ∧
    (readFormulaWithWork n fuel bits).2 ≤ 2 * bits.length + 4 := by
  obtain ⟨he, hb⟩ := (parser_work_pair n).1 fuel bits
  refine ⟨he, ?_⟩
  cases h : readFormulaWithWork n fuel bits with
  | mk answer cost =>
    cases answer <;> simp only [h, formulaBudget] at hb <;> omega

theorem formula_parser_consumption {n fuel : Nat} {bits suffix : List Bool}
    {p : UnboundedFormula (Fin n)} (h : readFormula n fuel bits = some (p, suffix)) :
    (readFormulaWithWork n fuel bits).2 + 2 * suffix.length + 1 ≤ 2 * bits.length := by
  obtain ⟨he, hb⟩ := (parser_work_pair n).1 fuel bits
  cases hc : readFormulaWithWork n fuel bits with
  | mk answer cost =>
    simp only [hc, h] at he
    subst answer
    simpa only [hc, formulaBudget] using hb

theorem readNatStream_correct (bits : List Bool) : readNatStream bits = readNat bits := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton tail bit ih =>
    have he : List.ofFn (Fin.snoc (α := fun _ => Bool) tail.get bit) = tail ++ [bit] := by
      rw [Fin.snoc_eq_append, List.ofFn_fin_append, List.ofFn_get]
      rfl
    unfold readNatStream
    rw [List.foldl_append]
    change 2 * readNatStream tail + (if bit then 1 else 0) = _
    rw [ih, ← he, readNat_ofFn, binaryValue_snoc]
    rfl

end NPOracle.ThresholdEncoding

namespace NPOracle.ActualRankEncoding

open ThresholdEncoding (readUnaryWithWork unary_parser_work readUnary_prefix unary readFormulaWithWork
  formula_parser_work formula_parser_consumption readNatStream_correct)

private theorem readFields_work {m : Nat} {A : Fin m → Type}
    (read : (i : Fin m) → List Bool → Option (A i × List Bool) × Nat) {sup cap : Nat}
    (hwork : ∀ i bits, bits.length ≤ sup → (read i bits).2 ≤ cap)
    (hsuffix : ∀ i bits a tail, (read i bits).1 = some (a, tail) → tail.length ≤ bits.length)
    (bits : List Bool) (hbits : bits.length ≤ sup) :
    (readFieldsWithWork read bits).1 = readFields (fun i code => (read i code).1) bits ∧
      (readFieldsWithWork read bits).2 ≤ (m + 1) * (cap + 1) ∧
      (∀ a tail, (readFieldsWithWork read bits).1 = some (a, tail) → tail.length ≤ bits.length) := by
  induction m generalizing bits with
  | zero =>
    simp only [readFieldsWithWork, readFields, Nat.zero_add, Nat.one_mul]
    exact ⟨by trivial, by omega, fun _ _ h => by cases h; rfl⟩
  | succ m ih =>
    generalize hfirst : read 0 bits = first
    obtain ⟨answer, work⟩ := first
    have hb := hwork 0 bits hbits
    have hcount : 1 + work ≤ cap + 1 := by simpa only [hfirst, Nat.add_comm] using Nat.succ_le_succ hb
    have hmul : (m + 1 + 1) * (cap + 1) = (m + 1) * (cap + 1) + (cap + 1) := Nat.succ_mul _ _
    cases answer with
    | none =>
      simp only [readFieldsWithWork, readFields, hfirst, bind, Option.bind_none, hmul]
      exact ⟨by trivial, hcount.trans (Nat.le_add_left _ _), fun _ _ h => by cases h⟩
    | some pair =>
      obtain ⟨head, rest⟩ := pair
      have hrest := hsuffix 0 bits head rest (by rw [hfirst])
      obtain ⟨he, htail, hlen⟩ := ih (fun i => read i.succ) (fun i => hwork i.succ)
        (fun i => hsuffix i.succ) rest (hrest.trans hbits)
      generalize hresult : readFieldsWithWork (fun i => read i.succ) rest = suffixRead
      obtain ⟨result, tailWork⟩ := suffixRead
      rw [hresult] at he htail hlen
      have hc : 1 + work + tailWork ≤ (m + 1 + 1) * (cap + 1) := by
        rw [hmul]
        omega
      cases result with
      | none =>
        simp only [readFieldsWithWork, readFields, hfirst, bind, Option.bind_some, Option.bind_none,
          hresult, ← he, Option.map_none]
        exact ⟨by trivial, hc, fun _ _ h => by cases h⟩
      | some out =>
        obtain ⟨f, suffix⟩ := out
        simp only [readFieldsWithWork, readFields, hfirst, bind, Option.bind_some, Option.pure_def,
          hresult, ← he, Option.map_some]
        exact ⟨by trivial, hc, fun _ _ h => by cases h; exact (hlen f suffix rfl).trans hrest⟩

private theorem unary_count_some {bits rest : List Bool} {n cost : Nat}
    (h : readUnaryWithWork bits = (some (n, rest), cost)) :
    cost + rest.length = bits.length ∧ n < bits.length := by
  have ⟨he, hc⟩ := unary_parser_work bits
  have hp := readUnary_prefix (he.symm.trans (congrArg Prod.fst h))
  simp only [h, Option.map_some, Option.getD_some] at hc
  refine ⟨hc, ?_⟩
  rw [hp, unary, List.length_append, List.length_append, List.length_replicate]
  simp
  omega

private theorem unary_cost_le (bits : List Bool) : (readUnaryWithWork bits).2 ≤ bits.length :=
  (Nat.le_add_right _ _).trans (unary_parser_work bits).2.le

private theorem gateFields_spec (n count sup : Nat) (bits : List Bool) (hb : bits.length ≤ sup) :
    (readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) bits).1 =
        readFields (fun i code => ThresholdEncoding.readFormula (n + i.val) code.length code) bits ∧
    (readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) bits).2 ≤
      (count + 1) * (3 * sup + 5) ∧
    (∀ f tail, (readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) bits).1 =
      some (f, tail) → tail.length ≤ bits.length) := by
  have h := readFields_work (fun (i : Fin count) => countedGate (n + i.val))
    (sup := sup) (cap := 3 * sup + 4) (fun i code hc => by
      have h := (formula_parser_work (n + i.val) code.length code).2
      simp only [countedGate]
      omega) (fun i code p tail hp => by
      have he := (formula_parser_work (n + i.val) code.length code).1
      have heq : ThresholdEncoding.readFormula (n + i.val) code.length code = some (p, tail) := he.symm.trans hp
      have hbudget := formula_parser_consumption heq
      omega) bits hb
  have hr : (fun (i : Fin count) code => (countedGate (n + i.val) code).1) =
      (fun (i : Fin count) code => ThresholdEncoding.readFormula (n + i.val) code.length code) := by
    funext i code
    exact (formula_parser_work (n + i.val) code.length code).1
  rw [hr] at h
  exact h

theorem circuit_parser_work (n : Nat) (bits : List Bool) :
    (readCircuitWithWork n bits).1 = readCircuit n bits ∧
    (readCircuitWithWork n bits).2 ≤ 8 * (bits.length + 1) ^ 2 := by
  have hu := (unary_parser_work bits).1
  have hb := unary_cost_le bits
  generalize hheader : readUnaryWithWork bits = parsedHeader
  obtain ⟨header, headWork⟩ := parsedHeader
  rw [hheader] at hu hb
  cases header with
  | none =>
    simp only [readCircuitWithWork, readCircuit, hheader, ← hu, bind, Option.bind_none]
    exact ⟨by trivial, by nlinarith only [hb]⟩
  | some pair =>
    obtain ⟨count, rest⟩ := pair
    have ⟨hlen, hcount⟩ := unary_count_some hheader
    have hv := (unary_parser_work rest).1
    have hc := unary_cost_le rest
    generalize hwire : readUnaryWithWork rest = wireResult
    obtain ⟨wire, wireWork⟩ := wireResult
    rw [hwire] at hv hc
    cases wire with
    | none =>
      simp only [readCircuitWithWork, readCircuit, hheader, hwire, ← hu, ← hv,
        bind, Option.bind_some, Option.bind_none]
      exact ⟨by trivial, by nlinarith only [hlen, hc]⟩
    | some pair =>
      obtain ⟨w, body⟩ := pair
      by_cases hgood : w < n + count
      · have hbody := (unary_count_some hwire).1
        have hbl : body.length ≤ bits.length := by omega
        obtain ⟨he, hcost, _⟩ := gateFields_spec n count bits.length body hbl
        have hmul := Nat.mul_le_mul_right (3 * bits.length + 5) (Nat.succ_le_succ hcount.le)
        have htotal :
            2 + headWork + wireWork +
              (readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) body).2 ≤
                8 * (bits.length + 1) ^ 2 := by
          nlinarith only [hlen, hbody, hcost, hmul]
        generalize hgate : readFieldsWithWork (fun (i : Fin count) => countedGate (n + i.val)) body = parsed
        obtain ⟨gates, cost⟩ := parsed
        rw [hgate] at he htotal
        cases gates with
        | none =>
          simp only [readCircuitWithWork, readCircuit, hheader, hwire, ← hu, ← hv, bind,
            Option.bind_some, dite_eq_left hgood, hgate, ← he, Option.map_none, Option.bind_none]
          exact ⟨by trivial, htotal⟩
        | some out =>
          obtain ⟨f, suffix⟩ := out
          simp only [readCircuitWithWork, readCircuit, hheader, hwire, ← hu, ← hv, bind,
            Option.bind_some, dite_eq_left hgood, hgate, ← he, Option.map_some, Option.pure_def]
          exact ⟨by trivial, htotal⟩
      · simp only [readCircuitWithWork, readCircuit, hheader, hwire, ← hu, ← hv,
          bind, Option.bind_some, dite_eq_right hgood]
        exact ⟨by trivial, by nlinarith only [hlen, hc]⟩

private theorem circuit_suffix_le {n : Nat} {code suffix : List Bool} {C : BooleanCircuit n}
    (h : (readCircuitWithWork n code).1 = some (C, suffix)) : suffix.length ≤ code.length := by
  have hparse := (circuit_parser_work n code).1.symm.trans h
  rw [readCircuit_prefix hparse, List.length_append]
  exact Nat.le_add_left _ _

theorem instance_parser_work (bits : List Bool) :
    (readInstanceWithWork bits).1 = readInstance bits ∧
    (readInstanceWithWork bits).2 ≤ 24 * (bits.length + 1) ^ 3 := by
  have hbound : 2 + 4 * bits.length + 9 * (bits.length + 1) ^ 3 +
      8 * (bits.length + 1) ^ 2 ≤ 24 * (bits.length + 1) ^ 3 := by
    nlinarith only [Nat.zero_le bits.length, Nat.zero_le (bits.length ^ 2),
      Nat.zero_le (bits.length ^ 3)]
  have he := (unary_parser_work bits).1
  have hc := unary_cost_le bits
  generalize hhead : readUnaryWithWork bits = header
  obtain ⟨head, headWork⟩ := header
  rw [hhead] at he hc
  cases head with
  | none =>
    simp only [readInstanceWithWork, readInstance, hhead, ← he, bind, Option.bind_none]
    exact ⟨by trivial, by omega⟩
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    have ⟨hlen, hn⟩ := unary_count_some hhead
    by_cases hsign : 2 * (n * n) ≤ rest.length
    · let body := rest.drop (2 * (n * n))
      have hbody : body.length ≤ bits.length := by
        rw [show body = rest.drop (2 * (n * n)) from rfl, List.length_drop]
        exact (Nat.sub_le _ _).trans (by omega)
      obtain ⟨hfields, hcost, hsuffix⟩ := readFields_work
        (fun (i : Fin n) => readCircuitWithWork i.val) (sup := bits.length)
        (cap := 8 * (bits.length + 1) ^ 2) (fun i code hcode => by
          refine (circuit_parser_work i.val code).2.trans ?_
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (fun _ _ _ _ h => circuit_suffix_le h) body hbody
      have hmap : (fun (i : Fin n) code => (readCircuitWithWork i.val code).1) =
          fun (i : Fin n) code => readCircuit i.val code := by
        funext i code
        exact (circuit_parser_work i.val code).1
      rw [hmap] at hfields
      have hlocalWork : (readFieldsWithWork (fun (i : Fin n) => readCircuitWithWork i.val) body).2 ≤
          9 * (bits.length + 1) ^ 3 := by
        calc
          _ ≤ (n + 1) * (8 * (bits.length + 1) ^ 2 + 1) := hcost
          _ ≤ (bits.length + 1) * (9 * (bits.length + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) (by nlinarith)
          _ = _ := by ring
      generalize hlocal : readFieldsWithWork (fun (i : Fin n) => readCircuitWithWork i.val) body = localRead
      obtain ⟨circuits, localWork⟩ := localRead
      rw [hlocal] at hfields hlocalWork hsuffix
      have hbudget (outWork suffixLength : Nat) (ho : outWork ≤ 8 * (bits.length + 1) ^ 2)
          (hs : suffixLength ≤ bits.length) :
          2 + headWork + rest.length + 4 * (n * n) + localWork + outWork + suffixLength ≤
            24 * (bits.length + 1) ^ 3 := by
        omega
      have hbodyEq : rest.drop (2 * (n * n)) = body := rfl
      cases circuits with
      | none =>
        simp only [readInstanceWithWork, readInstance, hhead, ← he, bind, Option.bind_some,
          hsign, ite_true, hbodyEq, hlocal, ← hfields, Option.bind_none]
        exact ⟨by trivial, by simpa only [Nat.add_zero] using hbudget 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
      | some pair =>
        obtain ⟨localCircuit, afterLocals⟩ := pair
        have hl := (hsuffix localCircuit afterLocals rfl).trans hbody
        obtain ⟨hout, houtWork⟩ := circuit_parser_work n afterLocals
        have hwork : (readCircuitWithWork n afterLocals).2 ≤ 8 * (bits.length + 1) ^ 2 :=
          houtWork.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        generalize houtput : readCircuitWithWork n afterLocals = outputRead
        obtain ⟨out, outWork⟩ := outputRead
        rw [houtput] at hout hwork
        cases out with
        | none =>
          simp only [readInstanceWithWork, readInstance, hhead, ← he, bind, Option.bind_some,
            hsign, ite_true, hbodyEq, hlocal, ← hfields, houtput, ← hout, Option.bind_none,
            Option.map_none, Option.getD_none, Nat.add_zero]
          exact ⟨by trivial, by simpa only [Nat.add_zero] using hbudget outWork 0 hwork (Nat.zero_le _)⟩
        | some pair =>
          obtain ⟨out, suffix⟩ := pair
          have hs := (circuit_suffix_le (congrArg Prod.fst houtput)).trans hl
          simp only [readInstanceWithWork, readInstance, hhead, ← he, bind, Option.bind_some,
            hsign, ite_true, hbodyEq, hlocal, ← hfields, houtput, ← hout, Option.pure_def,
            Option.map_some, Option.getD_some, readNatStream_correct]
          exact ⟨by trivial, hbudget outWork suffix.length hwork hs⟩
    · simp only [readInstanceWithWork, readInstance, hhead, ← he, bind, Option.bind_some, hsign, ite_false]
      exact ⟨by trivial, by omega⟩

private theorem check_parser_work_spec (input witness : List Bool) :
    (checkEncodingWithParserWork input witness).1 = (checkEncodingWithWork input witness).1 ∧
    (checkEncodingWithParserWork input witness).2 =
      (readInstanceWithWork input).2 + (checkEncodingWithWork input witness).2 := by
  have he := (instance_parser_work input).1
  generalize h : readInstanceWithWork input = parsed
  obtain ⟨result, cost⟩ := parsed
  rw [h] at he
  cases result with
  | none => simp [checkEncodingWithParserWork, checkEncodingWithWork, h, ← he]
  | some I =>
    generalize hc : checkInstanceWithWork I witness = checked
    obtain ⟨accepted, effort⟩ := checked
    simp [checkEncodingWithParserWork, checkEncodingWithWork, h, ← he, hc]

/-- An input-length bound for the complete verifier's parser and check
counters, including malformed instances and rejected certificates. -/
theorem encoded_parser_and_verifier_work (input witness : List Bool) :
    (checkEncodingWithParserWork input witness).1 = checkEncoding input witness ∧
    (checkEncodingWithParserWork input witness).2 ≤
      24 * (input.length + 1) ^ 3 + 20 * (input.length + 1) ^ 2 * 2 ^ (input.length + input.length) := by
  obtain ⟨hd, hw⟩ := check_parser_work_spec input witness
  refine ⟨hd.trans (checkEncodingWithWork_result input witness), ?_⟩
  rw [hw]
  exact Nat.add_le_add (instance_parser_work input).2
    ((checkEncodingWithWork_bound input witness).trans (verifierBudget_exponential input.length))

private theorem parser_verifier_bound_le_pow (L : Nat) :
    24 * (L + 1) ^ 3 + 20 * (L + 1) ^ 2 * 2 ^ (L + L) ≤ 2 ^ (4 * L + 6) := by
  have hL : L + 1 ≤ 2 ^ L := by
    induction L with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have h3 : (L + 1) ^ 3 ≤ 2 ^ (L * 3) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hL _
  have h23 : (L + 1) ^ 2 * 2 ^ (L + L) ≤ 2 ^ (4 * L) := by
    have h := Nat.mul_le_mul_right (2 ^ (L + L)) (Nat.pow_le_pow_left hL 2)
    rw [← pow_mul, ← pow_add, show L * 2 + (L + L) = 4 * L by omega] at h
    exact h
  have h34 : (L + 1) ^ 3 ≤ 2 ^ (4 * L) :=
    h3.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 24 * 2 ^ (4 * L) + 20 * 2 ^ (4 * L) := by
      rw [Nat.mul_assoc 20]
      exact Nat.add_le_add (Nat.mul_le_mul_left 24 h34) (Nat.mul_le_mul_left 20 h23)
    _ = 44 * 2 ^ (4 * L) := by ring
    _ ≤ 2 ^ (4 * L + 6) := by
      rw [pow_add, Nat.mul_comm (2 ^ (4 * L))]
      exact Nat.mul_le_mul_right _ (by decide)

/-- The existing actual-rank language has bounded certificates for the
combined parser and verifier counter. -/
theorem encoded_certificate_with_parser_work (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧
      (checkEncodingWithParserWork input witness).1 = true ∧
      (checkEncodingWithParserWork input witness).2 ≤ 2 ^ (4 * input.length + 6)) ↔ Language input := by
  constructor
  · rintro ⟨witness, hlen, haccept, _⟩
    have he := (encoded_parser_and_verifier_work input witness).1
    exact (checkEncoding_iff input).mp ⟨witness, hlen, he ▸ haccept⟩
  · intro h
    obtain ⟨witness, hlen, haccept⟩ := (checkEncoding_iff input).mpr h
    obtain ⟨he, hcost⟩ := encoded_parser_and_verifier_work input witness
    exact ⟨witness, hlen, he.trans haccept, hcost.trans (parser_verifier_bound_le_pow input.length)⟩

end NPOracle.ActualRankEncoding
