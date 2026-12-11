import Theoretical.Hierarchy.FixedMod.FixedModUniformModel
import Theoretical.Hierarchy.FixedMod.FixedModCounting
import Paper.RankPlanCircuit
import Theoretical.Hierarchy.Toda.TodaRawWriter
import Theoretical.Hierarchy.Advice.RawParityWitness
import Theoretical.Hierarchy.Advice.RawParityCircuitChecker
import Paper.CompleteNegative
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Hierarchy.Advice.RandomQueryBatch
import Theoretical.Hierarchy.Toda.TodaBatch
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Witness.MultiRoundSimBinary

open scoped BigOperators

namespace NPOracle.FixedModUniform

open SATQueryCertificate BitOracleTime BitEmit FixedModCounting BinaryResidue
  RawSATBatch TodaExistential.Timed AdaptiveSATBlocks
open Polynomial (C X eval_add eval_mul eval_comp eval_C eval_X eval_one)

/-! ### Reusable `BitEmit` and counting helpers -/

theorem eventCount_congr_equiv {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) {P : α → Prop} {Q : β → Prop} (h : ∀ a, P a ↔ Q (e a)) :
    eventCount α P = eventCount β Q := by
  rw [eventCount_card, eventCount_card]
  exact Nat.card_congr (e.subtypeEquiv h)

theorem eventCount_prod_and {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    eventCount (α × β) (fun x => P x.1 ∧ Q x.2) = eventCount α P * eventCount β Q := by
  let e : {x : α × β // P x.1 ∧ Q x.2} ≃ {a : α // P a} × {b : β // Q b} :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun y => ⟨(y.1.val, y.2.val), y.1.property, y.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [eventCount_card, eventCount_card, eventCount_card, Nat.card_congr e, Nat.card_prod]

theorem eventCount_allFalse (m : Nat) :
    eventCount (Transcript m) (fun x => allFalse x = true) = 1 := by
  let z : Transcript m := fun _ => false
  have hiff (x : Transcript m) : allFalse x = true ↔ x = z := by
    simp only [allFalse, List.all_eq_true, List.mem_ofFn, id_eq, Bool.not_eq_true',
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  let e : {x : Transcript m // allFalse x = true} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨z, (hiff z).mpr rfl⟩
      left_inv := fun x => Subtype.ext ((hiff x.val).mp x.property).symm
      right_inv := fun _ => rfl }
  rw [eventCount_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_unit]

theorem eventCount_binaryValue_lt {b k : Nat} (hk : k ≤ 2 ^ b) :
    eventCount (Transcript b) (fun x => binaryValue x < k) = k := by
  let e : {x : Transcript b // binaryValue x < k} ≃ Fin k :=
    { toFun := fun x => ⟨binaryValue x.val, x.property⟩
      invFun := fun i => ⟨binaryTranscript b i.val, by
        rw [binaryValue_encode, Nat.mod_eq_of_lt (i.isLt.trans_le hk)]
        exact i.isLt⟩
      left_inv := fun x => Subtype.ext (encode_binaryValue x.val)
      right_inv := fun i => Fin.ext (by
        change binaryValue (binaryTranscript b i.val) = i.val
        rw [binaryValue_encode, Nat.mod_eq_of_lt (i.isLt.trans_le hk)]) }
  rw [eventCount_card, Nat.card_congr e, Nat.card_fin]

theorem allFalse_tests {A : Type} {s : A → List Bool} {m : A → Nat}
    (hm : Counts s m) (x : ∀ a, Transcript (m a))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Tests s (fun a => allFalse (x a)) :=
  Tests.allBits hm (fun a i => !x a i)
    ((Tests.digit (f := fun z : Rows m => x z.1) (hx.row m) (fun z => z.2)
      (Counts.column s m)).not)

theorem binaryValue_eq_sum {b : Nat} (x : Transcript b) :
    binaryValue x = ∑ i : Fin b, if x i then 2 ^ (b - 1 - i.val) else 0 := by
  induction b with
  | zero => simp [binaryValue]
  | succ b ih =>
    rw [Fin.sum_univ_succ, binaryValue, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      ih (fun i => x i.succ)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, show b - (j.val + 1) = b - 1 - j.val by omega]

theorem binaryValue_counts {A : Type} {s : A → List Bool} {b : A → Nat}
    (hb : Counts s b) (size : Counts s (fun a => 2 ^ b a))
    (x : ∀ a, Transcript (b a)) (hx : Writes s (fun a => List.ofFn (x a))) :
    Counts s (fun a => binaryValue (x a)) := by
  refine (Counts.sum hb (fun a i => if x a i then 2 ^ (b a - 1 - i.val) else 0) ?_).same
    fun a => (binaryValue_eq_sum (x a)).symm
  have bit := Tests.digit (f := fun z : Rows b => x z.1) (hx.row b) (fun z => z.2)
    (Counts.column s b)
  have exp := ((hb.row b).sub (Counts.constant _ 1)).sub (Counts.column s b)
  exact bit.weight (exp.binaryPower (size.row b)
    (fun _ => Nat.pow_le_pow_right (by decide) (by omega)))

/-- Compile any uniformly `BitEmit`-testable predicate on `m a`-bit witnesses
into a P-uniform canonical circuit word whose exact `rawParityWitnessCount`
equals the number of accepting witnesses. -/
theorem emit_counting_circuit {A : Type} {s : A → List Bool} {m : A → Nat}
    (hm : Counts s m) (pred : ∀ a, Transcript (m a) → Bool)
    (hp : Tests (fun z : Σ a, Transcript (m a) => frame (s z.1) (List.ofFn z.2))
      (fun z => pred z.1 z.2)) :
    ∃ out : A → List Bool,
      Writes s out ∧
      (∀ a, ∃ q, readParityCircuit (out a) = some q ∧ q.1 = m a) ∧
      ∀ a, rawParityWitnessCount (out a) =
        eventCount (Transcript (m a)) (fun y => pred a y = true) := by
  obtain ⟨G, hG⟩ := hp
  obtain ⟨C, _, _, heval, hunif⟩ := RankPlanCircuit.generator_bool_circuit_family G
  let fixed (a : A) : List Bool := frame (s a) []
  let out (a : A) : List Bool := encodeParityCircuit ⟨m a, C (fixed a) (m a)⟩
  have hfix : Writes s fixed := (Writes.input s).pair (Writes.fixed s [])
  have hcode : Writes s (fun a => ActualRankEncoding.encodeCircuit (C (fixed a) (m a))) :=
    hunif hfix hm
  refine ⟨out, hm.unary.append hcode, fun a => ⟨⟨m a, C (fixed a) (m a)⟩,
    read_parity_circuit_encode _, rfl⟩, fun a => ?_⟩
  rw [raw_parity_witness_count_of_read (read_parity_circuit_encode ⟨m a, C (fixed a) (m a)⟩)]
  congr 1
  funext y
  have happ : fixed a ++ List.ofFn y = frame (s a) (List.ofFn y) := by simp [fixed, frame]
  have hy := (heval (fixed a) (m a) y (pred a y) (by rw [happ]; exact hG ⟨a, y⟩)).1
  exact congrArg (· = true) hy

/-! ### Explicit `BooleanCircuit` scaling and shifting -/

private theorem boolFormula_all_eval {α : Type} (ps : List (BoolFormula α)) (v : α → Bool) :
    (BoolFormula.all ps).eval v = ps.all (fun p => p.eval v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.eval v && (BoolFormula.all ps).eval v) = _
    rw [ih]; rfl

private theorem boolFormula_any_eval {α : Type} (ps : List (BoolFormula α)) (v : α → Bool) :
    (BoolFormula.any ps).eval v = ps.any (fun p => p.eval v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (p.eval v || (BoolFormula.any ps).eval v) = _
    rw [ih]; rfl

private theorem renameFormula_eval {α β : Type} (f : α → β) (v : β → Bool)
    (p : UnboundedFormula α) : (renameFormula f p).eval v = p.eval (v ∘ f) := by
  induction p with
  | literal _ => rfl
  | input _ => rfl
  | neg p ih => exact congrArg Bool.not ih
  | all args ih =>
    simp only [renameFormula, UnboundedFormula.eval, UnboundedFormula.lower,
      boolFormula_all_eval, List.all_map]
    exact congrArg (List.finRange _).all (funext fun i => ih i)
  | any args ih =>
    simp only [renameFormula, UnboundedFormula.eval, UnboundedFormula.lower,
      boolFormula_any_eval, List.any_map]
    exact congrArg (List.finRange _).any (funext fun i => ih i)

theorem scaleCircuit_eval (k b : Nat) {n : Nat} (C : BooleanCircuit n) (x : Transcript n)
    (pad : Transcript b) :
    (scaleCircuit k b C).eval (Fin.append x pad) =
      (C.eval x && decide (binaryValue pad < k)) := by
  let S := scaleCircuit k b C
  let v := S.values (Fin.append x pad) S.gateCount le_rfl
  have hrunS : S.Runs (Fin.append x pad) v := S.values_run _
  have hrunC : C.Runs x (fun w => v (scaleWire n b C.gateCount w).castSucc) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := hrunS.1 (i.castAdd b)
      rw [Fin.append_left] at hi
      dsimp only
      rw [show (scaleWire n b C.gateCount (i.castAdd C.gateCount)).castSucc =
        (i.castAdd b).castAdd S.gateCount by apply Fin.ext; simp [scaleWire, i.isLt]]
      exact hi
    · have hg := hrunS.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hgate : S.gate ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          renameFormula (scaleWire n b i.val) (C.gate i) := by
        simp [S, scaleCircuit, i.isLt]
      rw [hgate, renameFormula_eval] at hg
      dsimp only
      rw [show (scaleWire n b C.gateCount (i.natAdd n)).castSucc =
          (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin S.gateCount).natAdd (n + b) by
        apply Fin.ext; simp [scaleWire]; omega, hg]
      refine congrArg (fun env => (C.gate i).eval env) (funext fun j => congrArg v (Fin.ext ?_))
      by_cases hj : j.val < n <;> simp [scaleWire, hj]
  have hvC := C.runs_unique x hrunC (C.values_run x)
  have hout : S.eval (Fin.append x pad) =
      v ((⟨C.gateCount, Nat.lt_succ_self _⟩ : Fin S.gateCount).natAdd (n + b)) := congrArg v rfl
  change S.eval (Fin.append x pad) = _
  rw [hout, hrunS.2 ⟨C.gateCount, Nat.lt_succ_self _⟩]
  have hlast : S.gate ⟨C.gateCount, Nat.lt_succ_self _⟩ =
      UnboundedFormula.both (.input (scaleWire n b C.gateCount C.output))
        (UnboundedFormula.wordLt (fun j : Fin b => .input ⟨n + j.val, by omega⟩) k) := by
    simp [S, scaleCircuit]
  rw [hlast, UnboundedFormula.eval_both, UnboundedFormula.eval_input]
  have hlt : (UnboundedFormula.wordLt
      (fun j : Fin b => .input (α := Fin (n + b + C.gateCount)) ⟨n + j.val, by omega⟩) k).eval
      (fun j => v j.castSucc) = decide (binaryValue pad < k) := by
    apply Bool.eq_iff_iff.mpr
    rw [UnboundedFormula.wordLt_correct, decide_eq_true_eq]
    have hp : (fun j : Fin b =>
        (UnboundedFormula.input (α := Fin (n + b + C.gateCount)) ⟨n + j.val, by omega⟩).eval
          (fun w => v w.castSucc)) = pad := by
      funext j
      have hj := hrunS.1 (j.natAdd n)
      rw [Fin.append_right] at hj
      exact (congrArg v (Fin.ext rfl)).trans hj
    rw [hp]
  exact congrArg₂ (· && ·) (congrFun hvC C.output) hlt

theorem scaleCircuit_acceptingCount {k b n : Nat} (hk : k ≤ 2 ^ b) (C : BooleanCircuit n) :
    acceptingCount (scaleCircuit k b C) = k * acceptingCount C := by
  let e : Transcript (n + b) ≃ Transcript n × Transcript b := (Fin.appendEquiv (α := Bool) n b).symm
  rw [acceptingCount, eventCount_congr_equiv e (Q := fun p => C.eval p.1 = true ∧ binaryValue p.2 < k)]
  · rw [eventCount_prod_and (fun x => C.eval x = true) (fun pad => binaryValue pad < k),
      eventCount_binaryValue_lt hk, Nat.mul_comm]
    rfl
  · intro z
    obtain ⟨⟨x, pad⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) n b).surjective z
    simp [e, Fin.appendEquiv, scaleCircuit_eval]

theorem scaleCircuit_nonzero_iff {q₀ p b n : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    (hb : q₀ / p ≤ 2 ^ b) (C : BooleanCircuit n) :
    acceptingCount (scaleCircuit (q₀ / p) b C) % q₀ ≠ 0 ↔ acceptingCount C % p ≠ 0 := by
  have h := congrArg (· = true)
    (smaller_modulus_from_divisor hq hp hd (fun x : Transcript n => C.eval x))
  simp only [nonzeroMod, scaled_witness_count, bne_iff_ne, ne_eq] at h
  rw [scaleCircuit_acceptingCount hb]
  exact iff_of_eq h

theorem shiftCircuit_eval (p b : Nat) (r : Fin p) {n : Nat} (C : BooleanCircuit n)
    (flag : Bool) (x : Transcript n) (pad : Transcript b) :
    (shiftCircuit p b r C).eval (Fin.append (fun _ : Fin 1 => flag) (Fin.append x pad)) =
      if flag then (allFalse x && decide (binaryValue pad < offset p r))
      else (C.eval x && allFalse pad) := by
  let inp := Fin.append (fun _ : Fin 1 => flag) (Fin.append x pad)
  let S := shiftCircuit p b r C
  let v := S.values inp S.gateCount le_rfl
  have hrunS : S.Runs inp v := S.values_run _
  have hflag : v (⟨0, by omega⟩ : Fin (1 + (n + b) + C.gateCount)).castSucc = flag := by
    have h0 := hrunS.1 (⟨0, by omega⟩ : Fin (1 + (n + b)))
    have e0 : inp ⟨0, by omega⟩ = flag :=
      Fin.append_left (fun _ : Fin 1 => flag) (Fin.append x pad) 0
    exact (congrArg v (Fin.ext rfl)).trans (h0.trans e0)
  have hx (j : Fin n) : v (⟨1 + j.val, by omega⟩ : Fin (1 + (n + b) + C.gateCount)).castSucc = x j := by
    have hj := hrunS.1 ((j.castAdd b).natAdd 1)
    dsimp only [inp] at hj
    rw [Fin.append_right, Fin.append_left] at hj
    exact (congrArg v (Fin.ext rfl)).trans hj
  have hpad (j : Fin b) : v (⟨1 + n + j.val, by omega⟩ : Fin (1 + (n + b) + C.gateCount)).castSucc = pad j := by
    have hj := hrunS.1 ((j.natAdd n).natAdd 1)
    dsimp only [inp] at hj
    rw [Fin.append_right, Fin.append_right] at hj
    exact (congrArg v (Fin.ext (by simp; omega))).trans hj
  have hrunC : C.Runs x (fun w => v (shiftWire n b C.gateCount w).castSucc) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only
      exact (congrArg v (Fin.ext (by simp [shiftWire, i.isLt]))).trans (hx i)
    · have hg := hrunS.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hgate : S.gate ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          renameFormula (shiftWire n b i.val) (C.gate i) := by
        simp [S, shiftCircuit, i.isLt]
      rw [hgate, renameFormula_eval] at hg
      dsimp only
      rw [show (shiftWire n b C.gateCount (i.natAdd n)).castSucc =
          (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin S.gateCount).natAdd (1 + (n + b)) by
        apply Fin.ext; simp [shiftWire]; omega, hg]
      refine congrArg (fun env => (C.gate i).eval env) (funext fun j => congrArg v (Fin.ext ?_))
      by_cases hj : j.val < n <;> simp [shiftWire, hj]
  have hvC := C.runs_unique x hrunC (C.values_run x)
  have hout : S.eval inp =
      v ((⟨C.gateCount, Nat.lt_succ_self _⟩ : Fin S.gateCount).natAdd (1 + (n + b))) := congrArg v rfl
  change S.eval inp = _
  rw [hout, hrunS.2 ⟨C.gateCount, Nat.lt_succ_self _⟩]
  have hlast : S.gate ⟨C.gateCount, Nat.lt_succ_self _⟩ =
      UnboundedFormula.select (.input ⟨0, by omega⟩)
        (.both (.all fun j : Fin n => .neg (.input ⟨1 + j.val, by omega⟩))
          (UnboundedFormula.wordLt (fun j : Fin b => .input ⟨1 + n + j.val, by omega⟩) (offset p r)))
        (.both (.input (shiftWire n b C.gateCount C.output))
          (.all fun j : Fin b => .neg (.input ⟨1 + n + j.val, by omega⟩))) := by
    simp [S, shiftCircuit]
  rw [hlast, UnboundedFormula.eval_select, UnboundedFormula.eval_input,
    UnboundedFormula.eval_both, UnboundedFormula.eval_both, UnboundedFormula.eval_input]
  have hall {m : Nat} (f : Fin m → UnboundedFormula (Fin (1 + (n + b) + C.gateCount))) :
      (UnboundedFormula.all f).eval (fun w => v w.castSucc) =
        (List.ofFn fun j => (f j).eval (fun w => v w.castSucc)).all id := by
    simp [UnboundedFormula.eval, UnboundedFormula.lower, List.ofFn_eq_map, Function.comp_def]
  have hxZ : (UnboundedFormula.all (fun j : Fin n =>
      UnboundedFormula.neg (.input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + j.val, by omega⟩))).eval
      (fun w => v w.castSucc) = allFalse x := by
    rw [hall]; exact congrArg (fun l => l.all id) (congrArg List.ofFn (funext fun j => congrArg Bool.not (hx j)))
  have hpZ : (UnboundedFormula.all (fun j : Fin b =>
      UnboundedFormula.neg (.input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + n + j.val, by omega⟩))).eval
      (fun w => v w.castSucc) = allFalse pad := by
    rw [hall]; exact congrArg (fun l => l.all id) (congrArg List.ofFn (funext fun j => congrArg Bool.not (hpad j)))
  have hpL : (UnboundedFormula.wordLt
      (fun j : Fin b => .input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + n + j.val, by omega⟩)
      (offset p r)).eval (fun w => v w.castSucc) = decide (binaryValue pad < offset p r) := by
    apply Bool.eq_iff_iff.mpr
    rw [UnboundedFormula.wordLt_correct, decide_eq_true_eq]
    rw [show (fun j : Fin b =>
        (UnboundedFormula.input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + n + j.val, by omega⟩).eval
          (fun w => v w.castSucc)) = pad from funext fun j => hpad j]
  change (if v (⟨0, by omega⟩ : Fin (1 + (n + b) + C.gateCount)).castSucc = true then
      (UnboundedFormula.all fun j : Fin n =>
        UnboundedFormula.neg (.input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + j.val, by omega⟩)).eval
        (fun w => v w.castSucc) &&
      (UnboundedFormula.wordLt (fun j : Fin b =>
        .input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + n + j.val, by omega⟩) (offset p r)).eval
        (fun w => v w.castSucc)
    else
      v (shiftWire n b C.gateCount C.output).castSucc &&
      (UnboundedFormula.all fun j : Fin b =>
        UnboundedFormula.neg (.input (α := Fin (1 + (n + b) + C.gateCount)) ⟨1 + n + j.val, by omega⟩)).eval
        (fun w => v w.castSucc)) = _
  rw [hflag, hxZ, hpL, hpZ, congrFun hvC C.output]; rfl

theorem shift_pred_count {p b n : Nat} (hb : p ≤ 2 ^ b) (r : Fin p) (f : Transcript n → Bool) :
    eventCount (Transcript (1 + (n + b))) (fun y =>
      let (fl, rest) := readPair (m := 1) (n := n + b) y
      let (x, pad) := readPair (m := n) (n := b) rest
      (if fl 0 then allFalse x && decide (binaryValue pad < offset p r)
       else f x && allFalse pad) = true) =
      eventCount (Transcript n) (fun x => f x = true) + offset p r := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by have := r.isLt; omega)
  have hof : offset p r ≤ 2 ^ b := (Nat.mod_lt _ hp).le.trans hb
  let e1 : Transcript (1 + (n + b)) ≃ Transcript 1 × Transcript (n + b) :=
    (Fin.appendEquiv (α := Bool) 1 (n + b)).symm
  let e2 : Transcript (n + b) ≃ Transcript n × Transcript b :=
    (Fin.appendEquiv (α := Bool) n b).symm
  let e3 : Transcript 1 ≃ Bool :=
    { toFun := fun t => t 0
      invFun := fun b _ => b
      left_inv := fun t => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  let e : Transcript (1 + (n + b)) ≃ Bool × (Transcript n × Transcript b) :=
    e1.trans (Equiv.prodCongr e3 e2)
  let eSum : Bool × (Transcript n × Transcript b) ≃
      (Transcript n × Transcript b) ⊕ (Transcript n × Transcript b) :=
    { toFun := fun p => if p.1 then .inr p.2 else .inl p.2
      invFun := Sum.elim (fun p => (false, p)) (fun p => (true, p))
      left_inv := fun ⟨fl, p⟩ => by cases fl <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  let Q0 (q : Transcript n × Transcript b) : Prop := f q.1 = true ∧ allFalse q.2 = true
  let Q1 (q : Transcript n × Transcript b) : Prop := allFalse q.1 = true ∧ binaryValue q.2 < offset p r
  have hstep := eventCount_congr_equiv (e.trans eSum) (P := fun y =>
      let (fl, rest) := readPair (m := 1) (n := n + b) y
      let (x, pad) := readPair (m := n) (n := b) rest
      (if fl 0 then allFalse x && decide (binaryValue pad < offset p r)
       else f x && allFalse pad) = true)
    (Q := Sum.elim Q0 Q1) (by
      intro y
      obtain ⟨⟨fl, rest⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) 1 (n + b)).surjective y
      obtain ⟨⟨x, pad⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) n b).surjective rest
      have hr1 : readPair (m := 1) (n := n + b) (Fin.appendEquiv 1 (n + b) (fl, Fin.appendEquiv n b (x, pad))) =
          (fl, Fin.appendEquiv n b (x, pad)) := by ext i <;> simp [readPair, Fin.appendEquiv]
      have hr2 : readPair (m := n) (n := b) (Fin.appendEquiv n b (x, pad)) = (x, pad) := by
        ext i <;> simp [readPair, Fin.appendEquiv]
      simp only [Equiv.trans_apply, e, e1, e2, e3, eSum, Equiv.symm_apply_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_fn_mk, hr1, hr2]
      cases fl 0 <;> simp [Q0, Q1])
  rw [hstep, eventCount_card]
  let es : {s // Sum.elim Q0 Q1 s} ≃ {a // Q0 a} ⊕ {a // Q1 a} :=
    { toFun := fun s => match s with | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩ | ⟨.inr a, ha⟩ => .inr ⟨a, ha⟩
      invFun := fun | .inl a => ⟨.inl a.1, a.2⟩ | .inr a => ⟨.inr a.1, a.2⟩
      left_inv := fun ⟨s, _⟩ => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [Nat.card_congr es, Nat.card_sum]
  change Nat.card {a // Q0 a} + Nat.card {a // Q1 a} = _
  rw [← eventCount_card, ← eventCount_card]
  dsimp only [Q0, Q1]
  rw [eventCount_prod_and (fun x => f x = true) (fun pad => allFalse pad = true),
    eventCount_prod_and (fun x => allFalse x = true) (fun pad => binaryValue pad < offset p r),
    eventCount_allFalse, eventCount_allFalse, eventCount_binaryValue_lt hof, mul_one, one_mul]

theorem shiftCircuit_acceptingCount {p b n : Nat} (hb : p ≤ 2 ^ b) (r : Fin p)
    (C : BooleanCircuit n) :
    acceptingCount (shiftCircuit p b r C) = acceptingCount C + offset p r := by
  unfold acceptingCount
  rw [← shift_pred_count hb r C.eval]
  apply congrArg (eventCount _)
  funext y
  have hy : y = Fin.append (fun _ : Fin 1 => (readPair (m := 1) (n := n + b) y).1 0)
      (Fin.append (readPair (m := n) (n := b) (readPair (m := 1) (n := n + b) y).2).1
        (readPair (m := n) (n := b) (readPair (m := 1) (n := n + b) y).2).2) := by
    funext i
    refine Fin.addCases (fun a => by simp [readPair, Fin.eq_zero a]) (fun rest => ?_) i
    rw [Fin.append_right]
    refine Fin.addCases (fun a => by simp [readPair]) (fun a => by simp [readPair]) rest
  conv_lhs => rw [hy]
  rw [shiftCircuit_eval]

theorem shiftCircuit_readResidue {p b n : Nat} (hp : 0 < p) (hb : p ≤ 2 ^ b)
    (C : BooleanCircuit n) :
    readResidue (fun r : Fin p =>
      characteristic (modLanguage p) (encodeParityCircuit ⟨1 + (n + b), shiftCircuit p b r C⟩)) =
      some ⟨acceptingCount C % p, Nat.mod_lt _ hp⟩ := by
  have hfun : (fun r : Fin p =>
      characteristic (modLanguage p) (encodeParityCircuit ⟨1 + (n + b), shiftCircuit p b r C⟩)) =
      fun r : Fin p => nonzeroMod p (shiftedVerifier C.eval r) := by
    funext r
    rw [nonzeroMod, shifted_witness_count]
    apply Bool.eq_iff_iff.mpr
    simp only [characteristic, modLanguage, modCount,
      raw_parity_witness_count_of_read (read_parity_circuit_encode _), bne_iff_ne, decide_eq_true_eq]
    have hsc := shiftCircuit_acceptingCount hb r C
    unfold acceptingCount at hsc
    rw [hsc]
  rw [hfun]
  exact decode_all_residues hp C.eval

/-! ### `modLanguage` equivalence with `parityLanguage` and `InModP` -/

theorem modLanguage_two_iff (word : List Bool) :
    modLanguage 2 word ↔ BitOracleCount.parityLanguage word := by
  simp only [modLanguage, modCount, BitOracleCount.parityLanguage, ← raw_parity_witness_parity,
    beq_iff_eq]
  have h := Nat.mod_lt (rawParityWitnessCount word) (by decide : 0 < 2)
  omega

theorem parityLanguage_eq_mod2 : modLanguage 2 = BitOracleCount.parityLanguage :=
  funext fun w => propext (modLanguage_two_iff w)

theorem parityLanguage_in_mod2 :
    (∃ G : Generator, ∀ w, modLanguage 2 (G.generate w) ↔ BitOracleCount.parityLanguage w) ∧
    (∃ G : Generator, ∀ w, BitOracleCount.parityLanguage (G.generate w) ↔ modLanguage 2 w) := by
  obtain ⟨G, hG⟩ := BitEmit.self
  exact ⟨⟨G, fun w => by rw [hG]; exact modLanguage_two_iff w⟩,
         ⟨G, fun w => by rw [hG]; exact (modLanguage_two_iff w).symm⟩⟩

theorem modLanguage_in_modP (q₀ : Nat) : InModP q₀ (modLanguage q₀) := by
  let Z := Σ w : List Bool, Transcript w.length
  obtain ⟨hw, hx⟩ := read_frame (s := fun z : Z => frame z.1 (List.ofFn z.2))
    (w := Sigma.fst) (r := fun z => List.ofFn z.2) (Writes.input _)
  obtain ⟨V, hV⟩ := RawPorts.check (x := fun z => z.2) hw hx
  refine ⟨X, V, fun w => ?_⟩
  simp only [modLanguage, modCount, rawParityWitnessCount]
  let e : Transcript w.length ≃ Transcript (Polynomial.eval w.length X) :=
    Equiv.arrowCongr (finCongr (eval_X).symm) (Equiv.refl Bool)
  have heq : eventCount (Transcript w.length) (fun y => rawParityWitness w y = true) =
      eventCount (Transcript (Polynomial.eval w.length X))
        (fun y => V.generate (frame w (List.ofFn y)) = [true]) := by
    refine eventCount_congr_equiv e fun y => ?_
    have hvy := hV ⟨w, y⟩
    dsimp only at hvy
    have hof : List.ofFn (e y) = List.ofFn y := by
      apply List.ext_getElem <;> simp [e]
    rw [hof, hvy]
    simp
  change (eventCount (Transcript w.length) (fun y => rawParityWitness w y = true)) % q₀ ≠ 0 ↔ _
  rw [heq]

theorem inModP_many_one_modLanguage {q₀ : Nat} {L : List Bool → Prop} (hL : InModP q₀ L) :
    ∃ G : Generator, ∀ x, L x ↔ modLanguage q₀ (G.generate x) := by
  obtain ⟨w, V, hV⟩ := hL
  let m (x : List Bool) := w.eval x.length
  have hm : Counts (id : List Bool → List Bool) m := (Writes.input id).length.eval w
  let Z := Σ x : List Bool, Transcript (m x)
  have hpred : Tests (fun z : Z => frame (id z.1) (List.ofFn z.2))
      (fun z => decide (V.generate (frame z.1 (List.ofFn z.2)) = [true])) :=
    ((Writes.input _).map ⟨V, rfl⟩).equalWord (Writes.fixed _ [true])
  obtain ⟨out, ⟨G, hG⟩, _, hcnt⟩ := emit_counting_circuit hm
    (fun x y => decide (V.generate (frame x (List.ofFn y)) = [true])) hpred
  refine ⟨G, fun x => ?_⟩
  change L x ↔ modLanguage q₀ (G.generate (id x))
  rw [hG x, modLanguage, modCount, hcnt x, hV x]
  simp [m]

theorem many_one_random_reduction {L O : List Bool → Prop}
    (G : Generator) (hG : ∀ x, L x ↔ O (G.generate x)) :
    RandomQuery.RandomReduction L O := by
  have hstrip : Writes id (fun u : List Bool =>
      let n := (BitEmit.indexOnes.apply false u).length
      (BitStream.untag.apply false u).take n) :=
    ((Writes.input id).map (stream BitStream.untag false)).take (Writes.input id).ones
  obtain ⟨F, hF⟩ := hstrip.map ⟨G, rfl⟩
  refine ⟨F, 0, fun x => ?_⟩
  have h0 (t : Transcript ((0 : Polynomial Nat).eval x.length)) :
      characteristic O (F.generate (beforeInput x t)) = characteristic L x := by
    have hf : F.generate (beforeInput x t) = G.generate x := by
      have := hF (beforeInput x t)
      dsimp only [id_eq] at this
      rw [this]
      simp only [beforeInput, frame, List.append_assoc, BitEmit.first_ones, BitEmit.drop_index,
        List.length_replicate, List.take_left]
    rw [hf, characteristic, characteristic]
    exact decide_eq_decide.mpr (hG x).symm
  simp [h0, eventCount]

/-! ### Uniform divisor reduction and parallel residue-shift recovery -/

theorem scaleWord_exists (k : Nat) :
    ∃ G : Generator, ∀ w : List Bool,
      rawParityWitnessCount (G.generate w) = k * rawParityWitnessCount w := by
  let b := Nat.clog 2 k
  have hk : k ≤ 2 ^ b := Nat.le_pow_clog (by decide) k
  let m (w : List Bool) := w.length + b
  have hm : Counts (id : List Bool → List Bool) m :=
    (Writes.input id).length.add (Counts.constant id b)
  let Z := Σ w : List Bool, Transcript (m w)
  let s (z : Z) := frame z.1 (List.ofFn z.2)
  obtain ⟨hw, hy⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input s)
  obtain ⟨hx, hpad⟩ := Writes.blocks (n := fun _ => b) hw.length hy
  have hval := binaryValue_counts (Counts.constant s b) (Counts.constant s (2 ^ b))
    (fun z => (readPair z.2).2) hpad
  have hpred : Tests (fun z : Z => frame (id z.1) (List.ofFn z.2))
      (fun z => rawParityWitness z.1 (readPair z.2).1 && decide (binaryValue (readPair z.2).2 < k)) :=
    (RawPorts.check (x := fun z : Z => (readPair (m := z.1.length) (n := b) z.2).1) hw hx).and
      (hval.lt (Counts.constant s k))
  obtain ⟨out, ⟨G, hG⟩, _, hcnt⟩ := emit_counting_circuit hm
    (fun w y => rawParityWitness w (readPair (m := w.length) (n := b) y).1 &&
      decide (binaryValue (readPair (m := w.length) (n := b) y).2 < k)) hpred
  refine ⟨G, fun w => ?_⟩
  change rawParityWitnessCount (G.generate (id w)) = _
  rw [hG w, hcnt w]
  let e : Transcript (w.length + b) ≃ Transcript w.length × Transcript b :=
    (Fin.appendEquiv (α := Bool) w.length b).symm
  rw [eventCount_congr_equiv e
    (Q := fun p => rawParityWitness w p.1 = true ∧ binaryValue p.2 < k)]
  · rw [eventCount_prod_and (fun x => rawParityWitness w x = true) (fun pad => binaryValue pad < k),
      eventCount_binaryValue_lt hk, Nat.mul_comm]
    rfl
  · intro y
    obtain ⟨⟨x, pad⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) w.length b).surjective y
    have hr : readPair (m := w.length) (n := b) (Fin.appendEquiv w.length b (x, pad)) = (x, pad) := by
      ext i <;> simp [readPair, Fin.appendEquiv]
    dsimp only [e]
    rw [Equiv.symm_apply_apply, hr]
    simp

theorem mod_divisor_reduction {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀) :
    ∃ G : Generator, ∀ w : List Bool, modLanguage p w ↔ modLanguage q₀ (G.generate w) := by
  obtain ⟨G, hG⟩ := scaleWord_exists (q₀ / p)
  refine ⟨G, fun w => ?_⟩
  have h := congrArg (· = true)
    (smaller_modulus_from_divisor hq hp hd (fun x : Transcript w.length => rawParityWitness w x))
  simp only [nonzeroMod, scaled_witness_count, bne_iff_ne, ne_eq] at h
  simp only [modLanguage, modCount, hG w]
  exact (iff_of_eq h).symm

theorem inModP_of_dvd {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    {L : List Bool → Prop} (hL : InModP p L) : InModP q₀ L := by
  obtain ⟨w, V, hV⟩ := hL
  let k := q₀ / p
  let b := Nat.clog 2 k
  have hk : k ≤ 2 ^ b := Nat.le_pow_clog (by decide) k
  let Z := Σ x : List Bool, Transcript (w.eval x.length + b)
  let s (z : Z) := frame z.1 (List.ofFn z.2)
  obtain ⟨hx, hy⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input s)
  obtain ⟨hu, hpad⟩ := Writes.blocks (n := fun _ => b) (hx.length.eval w) hy
  have hcheck : Tests s (fun z =>
      decide (V.generate (frame z.1 (List.ofFn (readPair z.2).1)) = [true])) :=
    ((hx.pair hu).map ⟨V, rfl⟩).equalWord (Writes.fixed s [true])
  have hval := binaryValue_counts (Counts.constant s b) (Counts.constant s (2 ^ b))
    (fun z => (readPair z.2).2) hpad
  obtain ⟨W, hW⟩ := hcheck.and (hval.lt (Counts.constant s k))
  refine ⟨w + C b, W, fun x => ?_⟩
  rw [hV x, show (w + C b).eval x.length = w.eval x.length + b by simp]
  let e : Transcript (w.eval x.length + b) ≃ Transcript (w.eval x.length) × Transcript b :=
    (Fin.appendEquiv (α := Bool) (w.eval x.length) b).symm
  have heq : eventCount (Transcript (w.eval x.length + b))
      (fun y => W.generate (frame x (List.ofFn y)) = [true]) =
      k * eventCount (Transcript (w.eval x.length))
        (fun u => V.generate (frame x (List.ofFn u)) = [true]) := by
    rw [eventCount_congr_equiv e
      (Q := fun p => V.generate (frame x (List.ofFn p.1)) = [true] ∧ binaryValue p.2 < k)]
    · rw [eventCount_prod_and
        (fun u => V.generate (frame x (List.ofFn u)) = [true])
        (fun pad => binaryValue pad < k),
        eventCount_binaryValue_lt hk, Nat.mul_comm]
    · intro y
      have hwy := hW ⟨x, y⟩
      dsimp only [s] at hwy
      rw [hwy]
      obtain ⟨⟨u, pad⟩, rfl⟩ := (Fin.appendEquiv (α := Bool) (w.eval x.length) b).surjective y
      have hr : readPair (m := w.eval x.length) (n := b)
          (Fin.appendEquiv (w.eval x.length) b (u, pad)) = (u, pad) := by
        ext i <;> simp [readPair, Fin.appendEquiv]
      dsimp only [e]
      rw [Equiv.symm_apply_apply, hr]
      simp
  rw [heq]
  classical
  have h := congrArg (· = true)
    (smaller_modulus_from_divisor hq hp hd
      (fun u : Transcript (w.eval x.length) => decide (V.generate (frame x (List.ofFn u)) = [true])))
  simp only [nonzeroMod, scaled_witness_count, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact (iff_of_eq h).symm

theorem inBPPNPBatch_of_many_one {L O : List Bool → Prop}
    (G : Generator) (hG : ∀ x, L x ↔ O (G.generate x)) (hO : InBPPNPBatch O) :
    InBPPNPBatch L :=
  batch_np_iff_sat.mpr (RandomQuery.batch_closed L O (many_one_random_reduction G hG)
    (batch_np_iff_sat.mp hO))

theorem inBPPNPBatch_of_dvd {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    (h : InBPPNPBatch (modLanguage q₀)) : InBPPNPBatch (modLanguage p) := by
  obtain ⟨G, hG⟩ := mod_divisor_reduction hq hp hd
  exact inBPPNPBatch_of_many_one G hG h

theorem inBPPNPBatch_modLanguage_of_class {q₀ : Nat}
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) : InBPPNPBatch (modLanguage q₀) :=
  h (modLanguage q₀) (modLanguage_in_modP q₀)

theorem inBPPNPBatch_prime_of_class {p q₀ : Nat} (hq : 0 < q₀) (hp : 0 < p) (hd : p ∣ q₀)
    (h : ∀ L, InModP q₀ L → InBPPNPBatch L) : InBPPNPBatch (modLanguage p) :=
  inBPPNPBatch_of_dvd hq hp hd (inBPPNPBatch_modLanguage_of_class h)

/-- Uniform polynomial-time compiler producing all `p` shifted circuit words
for a raw input word `w`, with `rawParityWitnessCount (shift w r) =
rawParityWitnessCount w + offset p r`. -/
theorem mod_residue_shift_writer (p : Nat) (hp : 0 < p) :
    ∃ shift : List Bool → Fin p → List Bool,
      Writes (fun z : List Bool × Fin p => ThresholdEncoding.unary z.2.val ++ z.1)
        (fun z => shift z.1 z.2) ∧
      (∀ w r, rawParityWitnessCount (shift w r) = rawParityWitnessCount w + offset p r) ∧
      (∀ w, readResidue (fun r : Fin p => characteristic (modLanguage p) (shift w r)) =
        some ⟨modCount p w, Nat.mod_lt _ hp⟩) ∧
      ∃ B : Polynomial Nat, ∀ w r, (shift w r).length ≤ B.eval w.length := by
  let b := Nat.clog 2 p
  have hb : p ≤ 2 ^ b := Nat.le_pow_clog (by decide) p
  let A := List Bool × Fin p
  let sA (a : A) := ThresholdEncoding.unary a.2.val ++ a.1
  let m (a : A) := 1 + (a.1.length + b)
  obtain ⟨hrA, hwA⟩ := Writes.splitUnary (n := fun a : A => a.2.val) (w := Prod.fst) (Writes.input sA)
  have hm : Counts sA m :=
    (Counts.constant sA 1).add (hwA.length.add (Counts.constant sA b))
  let Z := Σ a : A, Transcript (m a)
  let sZ (z : Z) := frame (sA z.1) (List.ofFn z.2)
  obtain ⟨haZ, hyZ⟩ := read_frame (s := sZ) (w := fun z => sA z.1) (r := fun z => List.ofFn z.2)
    (Writes.input sZ)
  obtain ⟨hrZ, hwZ⟩ := Writes.splitUnary (n := fun z : Z => z.1.2.val) (w := fun z => z.1.1) haZ
  obtain ⟨hfl, hrest⟩ := Writes.blocks (m := fun _ => 1) (n := fun z => z.1.1.length + b)
    (Counts.constant sZ 1) hyZ
  obtain ⟨hx, hpad⟩ := Writes.blocks (n := fun _ => b) hwZ.length hrest
  have hflBit : Tests sZ (fun z => (readPair z.2).1 0) :=
    Tests.digit (f := fun z : Z => (readPair z.2).1) hfl (fun _ => 0) (Counts.constant sZ 0)
  have hof : Counts sZ (fun z => offset p z.1.2) :=
    ((Counts.constant sZ p).sub hrZ).mod (Counts.constant sZ p)
  have hval := binaryValue_counts (Counts.constant sZ b) (Counts.constant sZ (2 ^ b))
    (fun z => (readPair (readPair z.2).2).2) hpad
  have hbranch1 := (allFalse_tests hwZ.length (fun z => (readPair (readPair z.2).2).1) hx).and
    (hval.lt hof)
  have hbranch0 := (RawPorts.check (x := fun z => (readPair (readPair z.2).2).1) hwZ hx).and
    (allFalse_tests (Counts.constant sZ b) (fun z => (readPair (readPair z.2).2).2) hpad)
  obtain ⟨out, hout, _, hcnt⟩ := emit_counting_circuit hm
    (fun a y =>
      let (fl, rest) := readPair (m := 1) (n := a.1.length + b) y
      let (x, pad) := readPair (m := a.1.length) (n := b) rest
      if fl 0 then allFalse x && decide (binaryValue pad < offset p a.2)
      else rawParityWitness a.1 x && allFalse pad)
    (hflBit.cond hbranch1 hbranch0)
  obtain ⟨P, hP⟩ := hout.length.bound
  refine ⟨fun w r => out (w, r), hout, fun w r => ?_, fun w => ?_,
    P.comp (C p + X + C 1), fun w r => ?_⟩
  · rw [hcnt (w, r)]
    exact shift_pred_count hb r (rawParityWitness w)
  · have hfun : (fun r : Fin p => characteristic (modLanguage p) (out (w, r))) =
        fun r : Fin p => nonzeroMod p (shiftedVerifier (rawParityWitness w) r) := by
      funext r
      rw [nonzeroMod, shifted_witness_count]
      apply Bool.eq_iff_iff.mpr
      have hcr : rawParityWitnessCount (out (w, r)) = rawParityWitnessCount w + offset p r := by
        rw [hcnt (w, r)]; exact shift_pred_count hb r (rawParityWitness w)
      simp only [characteristic, modLanguage, modCount, hcr, bne_iff_ne, decide_eq_true_iff]
      rfl
    rw [hfun]
    exact decode_all_residues hp (rawParityWitness w)
  · refine (hP (w, r)).trans ?_
    rw [eval_comp]
    apply nat_polynomial_eval_monotone
    simp only [sA, List.length_append, ThresholdEncoding.unary_length, eval_add, eval_C, eval_X]
    have := r.isLt
    omega

/-- Recovering `modCount p` from a single batch of `p` parallel `modLanguage p`
queries, packaged with uniform `BitEmit` query-emission and length bounds. -/
theorem mod_residue_from_nonzero_batch (p : Nat) (hp : 0 < p) :
    ∃ (G : Generator), ∀ w : List Bool,
      ∃ qs : Fin p → List Bool,
        RawSATBatch.frameWords (List.ofFn qs) = G.generate w ∧
        (∀ r, rawParityWitnessCount (qs r) = rawParityWitnessCount w + offset p r) ∧
        readResidue (fun r => characteristic (modLanguage p) (qs r)) =
          some ⟨modCount p w, Nat.mod_lt _ hp⟩ := by
  obtain ⟨shift, hshift, hcnt, hrec, _⟩ := mod_residue_shift_writer p hp
  have hrow : Writes (rowInput (id : List Bool → List Bool) (fun _ => p))
      (fun z : Rows (fun _ : List Bool => p) => shift z.1 z.2) :=
    hshift.reindex (fun z : Rows (fun _ : List Bool => p) => (z.1, z.2))
  obtain ⟨G, hG⟩ := MultiRoundSim.frameWords_writer
    (Counts.constant (id : List Bool → List Bool) p) shift hrow
  exact ⟨G, fun w => ⟨fun r => shift w r, (hG w).symm, hcnt w, hrec w⟩⟩

end NPOracle.FixedModUniform
