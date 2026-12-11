import Theoretical.Games.GameComplexityG1Bank
import Theoretical.Machines.Core.ClockedLayout
import Theoretical.Games.GameRank
import Paper.CompleteNegative

/-! Proofs for G1: size bounds, exact evaluation, `0^q`/`1^q` vanishing, exact
alternation rank `A(G, g) = 2M`, and polynomial-time `BitEmit` compilation (§16, G.2). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier
open BitEmit TwoProverGame ClockedLayout

private theorem total_le_of {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    total f ≤ total g := by
  unfold total; generalize List.finRange k = xs
  induction xs with | nil => simp | cons x xs ih => simp; have := h x; omega

private theorem total_gateCount_le_size {n k : Nat} (Cs : Fin k → BooleanCircuit n) :
    GateBank.prefixGates Cs k ≤ total (fun j => SuccinctGame.circuitSize (Cs j)) := by
  unfold GateBank.prefixGates
  rw [List.take_of_length_le (by simp)]
  exact total_le_of fun j => by unfold SuccinctGame.circuitSize; omega

theorem compileGame_size (G : SuccinctGame) (K : Nat) :
    (compileGame G K).queries = G.r + 2 + G.q₁ + G.q₂ + 2 * (G.a₁ + G.a₂) ∧
    (compileGame G K).outputCircuit.gateCount ≤ G.size ∧
    (compileGame G K).outputCircuit.formulaNodes ≤ 10 * G.size + 14 := by
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 2 + G.q₁ + G.q₂ + 2 * (G.a₁ + G.a₂) := by
    simp only [gameQueries, clockWidth, featureWidth, replyWidth]; omega
  refine ⟨hq, ?_, ?_⟩
  · change (compileGameBank G).gateCount + 1 ≤ G.size
    rw [compileGameBank_gateCount]
    have h1 := total_gateCount_le_size G.question₁
    have h2 := total_gateCount_le_size G.question₂
    unfold totalSubGates accBase q1Total q2Total SuccinctGame.size SuccinctGame.circuitSize at *
    omega
  · change ((compileGameBank G).pushOutput _).formulaNodes ≤ _
    rw [GateBank.formulaNodes_pushOutput]
    have hbn : (compileGameBank G).nodes =
        total (fun j => (G.question₁ j).formulaNodes) +
        total (fun j => (G.question₂ j).formulaNodes) + G.accept.formulaNodes := by
      unfold compileGameBank
      rw [GateBank.nodes_append, GateBank.nodes_appendArray, GateBank.nodes_appendArray]
      simp [GateBank.nodes, GateBank.empty, total]
    have hs1 : total (fun j => (G.question₁ j).formulaNodes) ≤
        total (fun j => SuccinctGame.circuitSize (G.question₁ j)) :=
      total_le_of fun j => by unfold SuccinctGame.circuitSize; omega
    have hs2 : total (fun j => (G.question₂ j).formulaNodes) ≤
        total (fun j => SuccinctGame.circuitSize (G.question₂ j)) :=
      total_le_of fun j => by unfold SuccinctGame.circuitSize; omega
    set W := gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ + (compileGameBank G).gateCount
    have hfs : (finalGameFormula G.r G.q₁ G.q₂ G.a₁ G.a₂ (compileGameBank G).gateCount
        (fun j => ⟨q1OutNat G j, q1OutNat_lt G j⟩)
        (fun j => ⟨q2OutNat G j, q2OutNat_lt G j⟩)
        ⟨accOutNat G, accOutNat_lt G⟩).size ≤ 14 + 9 * (G.q₁ + G.q₂ + G.a₁ + G.a₂) := by
      unfold finalGameFormula
      simp only [UnboundedFormula.size_both, UnboundedFormula.size_neg, UnboundedFormula.size_input]
      have ha1 := UnboundedFormula.size_all_le
        (fun j : Fin G.q₁ => UnboundedFormula.agree (α := Fin W)
          (.input ⟨G.r + 2 + j.val, by omega⟩) (.input ⟨q1OutNat G j, q1OutNat_lt G j⟩)) 9
        (fun _ => by rw [UnboundedFormula.size_agree]; simp)
      have ha2 := UnboundedFormula.size_all_le
        (fun j : Fin G.q₂ => UnboundedFormula.agree (α := Fin W)
          (.input ⟨G.r + 2 + G.q₁ + j.val, by omega⟩) (.input ⟨q2OutNat G j, q2OutNat_lt G j⟩)) 9
        (fun _ => by rw [UnboundedFormula.size_agree]; simp)
      have ha3 := UnboundedFormula.size_all_le
        (fun j : Fin G.a₁ => UnboundedFormula.xor (α := Fin W)
          (.input ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩)
          (.input ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩)) 9
        (fun _ => by unfold UnboundedFormula.xor; simp)
      have ha4 := UnboundedFormula.size_all_le
        (fun j : Fin G.a₂ => UnboundedFormula.xor (α := Fin W)
          (.input ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩)
          (.input ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩)) 9
        (fun _ => by unfold UnboundedFormula.xor; simp)
      omega
    unfold SuccinctGame.size SuccinctGame.circuitSize at *
    omega

theorem compileOutput_eval_iff (G : SuccinctGame)
    (x : Transcript (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂)) :
    (compileOutput G).eval x = true ↔
      have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
      let tape : Transcript G.r := fun j => x ⟨j.val, by omega⟩
      let rep₁ : Transcript G.a₁ := fun j => x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩
      let rep₂ : Transcript G.a₂ := fun j => x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩
      x ⟨G.r, by omega⟩ = false ∧
      x ⟨G.r + 1, by omega⟩ = true ∧
      (∀ j : Fin G.q₁, x ⟨G.r + 2 + j.val, by omega⟩ = (G.question₁ j).eval tape) ∧
      (∀ j : Fin G.q₂, x ⟨G.r + 2 + G.q₁ + j.val, by omega⟩ = (G.question₂ j).eval tape) ∧
      (∀ j : Fin G.a₁, x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩ = !rep₁ j) ∧
      (∀ j : Fin G.a₂, x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩ = !rep₂ j) ∧
      G.accept.eval (packAcceptInput tape rep₁ rep₂) = true := by
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
  let q := gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂
  let B := compileGameBank G
  let v := B.eval x
  have hv := GateBank.eval_runs B x
  have hin : ∀ (k : Nat) (hk : k < q), v ⟨k, by omega⟩ = x ⟨k, hk⟩ := fun k hk => hv.1 ⟨k, hk⟩
  let tw := tapeWire G.r G.q₁ G.q₂ G.a₁ G.a₂
  let aw := acceptWire G.r G.q₁ G.q₂ G.a₁ G.a₂
  let b1 := GateBank.appendArray tw (GateBank.empty q) G.question₁
  let b2 := GateBank.appendArray tw b1 G.question₂
  have hb1 : b1.gateCount = q1Total G := by simp [b1, GateBank.appendArray_gateCount', GateBank.empty, q1Total]
  have hb2 : b2.gateCount = accBase G := by simp [b2, GateBank.appendArray_gateCount', hb1, accBase, q2Total]
  have hq1 : ∀ j : Fin G.q₁, v ⟨q1OutNat G j, q1OutNat_lt G j⟩ = (G.question₁ j).eval (fun t => x ⟨t.val, by omega⟩) := by
    intro j
    have hlt1 : q1OutNat G j < q + b1.gateCount := by
      rw [hb1]; unfold q1OutNat remapWireNat tapeWireNat q1Base q1Total
      split
      · omega
      · have := (G.question₁ j).output.isLt; have := prefixGates_add_le' G.question₁ j; omega
    have h1 := GateBank.eval_append_prefix b2 aw G.accept x (q1OutNat G j) (by rw [hb2, hb1] at *; unfold accBase at *; omega)
    have h2 := GateBank.eval_appendArray_prefix tw b1 G.question₂ x (q1OutNat G j) hlt1
    have hsub := GateBank.eval_appendArray_sub tw (GateBank.empty q) G.question₁ x j
    refine h1.trans (h2.trans ((congrArg (b1.eval x) (Fin.ext ?_)).trans hsub))
    unfold q1OutNat remapWireNat q1Base GateBank.empty
    dsimp only [Fin.val_mk]
    by_cases h : (G.question₁ j).output.val < G.r <;> simp [h, tw, tapeWire, tapeWireNat]
  have hq2 : ∀ j : Fin G.q₂, v ⟨q2OutNat G j, q2OutNat_lt G j⟩ = (G.question₂ j).eval (fun t => x ⟨t.val, by omega⟩) := by
    intro j
    have hlt2 : q2OutNat G j < q + b2.gateCount := by
      rw [hb2]; unfold q2OutNat remapWireNat tapeWireNat q2Base accBase q2Total
      split
      · omega
      · have := (G.question₂ j).output.isLt; have := prefixGates_add_le' G.question₂ j; omega
    have h1 := GateBank.eval_append_prefix b2 aw G.accept x (q2OutNat G j) hlt2
    have hsub := GateBank.eval_appendArray_sub tw b1 G.question₂ x j
    refine h1.trans ((congrArg (b2.eval x) (Fin.ext ?_)).trans hsub)
    unfold q2OutNat remapWireNat q2Base
    dsimp only [Fin.val_mk]; rw [hb1]
    by_cases h : (G.question₂ j).output.val < G.r <;> simp [h, tw, tapeWire, tapeWireNat]
  have hacc : v ⟨accOutNat G, accOutNat_lt G⟩ = G.accept.eval (packAcceptInput
      (fun j => x ⟨j.val, by omega⟩)
      (fun j => x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩)
      (fun j => x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩)) := by
    have hsub := GateBank.eval_append_sub b2 aw G.accept x G.accept.output.val G.accept.output.isLt
    have hlhs : v ⟨accOutNat G, accOutNat_lt G⟩ = G.accept.eval (fun u => x (aw u)) :=
      (congrArg (B.eval x) (Fin.ext (by
        unfold accOutNat remapWireNat aw acceptWire
        dsimp only; rw [hb2]; split <;> simp))).trans hsub
    rw [hlhs]; congr 1; funext u
    unfold packAcceptInput aw acceptWire acceptWireNat
    refine Fin.addCases (fun u12 => ?_) (fun u3 => ?_) u
    · refine Fin.addCases (fun u1 => ?_) (fun u2 => ?_) u12
      · simp [Fin.append_left, u1.isLt]
      · simp [Fin.append_left, Fin.append_right, show ¬ G.r + u2.val < G.r by omega, u2.isLt]
    · simp only [Fin.append_right, Fin.val_natAdd, show ¬ G.r + G.a₁ + u3.val < G.r by omega,
        show ¬ G.r + G.a₁ + u3.val < G.r + G.a₁ by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [compileOutput, GateBank.eval_pushOutput]
  unfold finalGameFormula
  simp only [UnboundedFormula.eval_both, UnboundedFormula.eval_neg, UnboundedFormula.eval_input,
    UnboundedFormula.eval_all, UnboundedFormula.eval_agree, UnboundedFormula.eval_xor,
    Bool.and_eq_true, Bool.not_eq_true']
  have hxf : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
  have hxt : ∀ a b : Bool, (a ^^ b) = true ↔ b = !a := by decide
  change (v ⟨G.r, by omega⟩ = false ∧ v ⟨G.r + 1, by omega⟩ = true ∧
    (∀ j : Fin G.q₁, (v ⟨G.r + 2 + j.val, by omega⟩ ^^ v ⟨q1OutNat G j, q1OutNat_lt G j⟩) = false) ∧
    (∀ j : Fin G.q₂, (v ⟨G.r + 2 + G.q₁ + j.val, by omega⟩ ^^ v ⟨q2OutNat G j, q2OutNat_lt G j⟩) = false) ∧
    (∀ j : Fin G.a₁, (v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩ ^^ v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩) = true) ∧
    (∀ j : Fin G.a₂, (v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩ ^^ v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩) = true) ∧
    v ⟨accOutNat G, accOutNat_lt G⟩ = true) ↔ _
  have hv0 : v ⟨G.r, by omega⟩ = x ⟨G.r, by omega⟩ := hin G.r (by omega)
  have hv1 : v ⟨G.r + 1, by omega⟩ = x ⟨G.r + 1, by omega⟩ := hin (G.r + 1) (by omega)
  have hvq1 : ∀ j : Fin G.q₁, v ⟨G.r + 2 + j.val, by omega⟩ = x ⟨G.r + 2 + j.val, by omega⟩ := fun j => hin _ (by omega)
  have hvq2 : ∀ j : Fin G.q₂, v ⟨G.r + 2 + G.q₁ + j.val, by omega⟩ = x ⟨G.r + 2 + G.q₁ + j.val, by omega⟩ := fun j => hin _ (by omega)
  have hva1 : ∀ j : Fin G.a₁, v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩ = x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩ := fun j => hin _ (by omega)
  have hva1' : ∀ j : Fin G.a₁, v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩ = x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩ := fun j => hin _ (by omega)
  have hva2 : ∀ j : Fin G.a₂, v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩ = x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩ := fun j => hin _ (by omega)
  have hva2' : ∀ j : Fin G.a₂, v ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩ = x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩ := fun j => hin _ (by omega)
  simp only [hv0, hv1, hvq1, hvq2, hva1, hva1', hva2, hva2', hq1, hq2, hacc, hxf, hxt]

theorem compileOutput_zero (G : SuccinctGame) :
    (compileOutput G).eval (zeroTranscript _) = false := by
  cases h : (compileOutput G).eval (zeroTranscript _) with
  | false => rfl
  | true => exact Bool.noConfusion ((compileOutput_eval_iff G _).mp h).2.1

theorem compileOutput_ones (G : SuccinctGame) :
    (compileOutput G).eval (fun _ => true) = false := by
  cases h : (compileOutput G).eval (fun _ => true) with
  | false => rfl
  | true => exact Bool.noConfusion ((compileOutput_eval_iff G _).mp h).1

theorem compileSigns_graph (r q₁ q₂ a₁ a₂ : Nat) :
    (compileSigns r q₁ q₂ a₁ a₂).graph =
      ClockedLayout.graph (c := clockWidth r) (fun i j => explicitGuard q₁ q₂ a₁ a₂ i j = true) := by
  have hq : gameQueries r q₁ q₂ a₁ a₂ = clockWidth r + (featureWidth q₁ q₂ + replyWidth a₁ a₂) := rfl
  have hpos : ∀ (i : Fin (gameQueries r q₁ q₂ a₁ a₂)) (j : Fin i.val),
      compilePos r q₁ q₂ a₁ a₂ i.val j.val = true ↔
        ∃ x y, i = replySlot (clockWidth r) (featureWidth q₁ q₂) x ∧
          j.val = (featureSlot (clockWidth r) (replyWidth a₁ a₂) y).val ∧
          explicitGuard q₁ q₂ a₁ a₂ x y = true := by
    intro i j
    have hi := i.isLt; have hj := j.isLt
    simp only [compilePos, replySlot, featureSlot]
    constructor
    · intro h
      by_cases h1 : clockWidth r + featureWidth q₁ q₂ ≤ i.val
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : clockWidth r ≤ j.val ∧ j.val < clockWidth r + featureWidth q₁ q₂
        · simp only [h2, and_self, ↓reduceIte] at h
          refine ⟨⟨i.val - (clockWidth r + featureWidth q₁ q₂), by omega⟩,
            ⟨j.val - clockWidth r, by omega⟩, Fin.ext (by dsimp; omega), by dsimp; omega, ?_⟩
          exact h
        · simp only [h2, ↓reduceIte, Bool.false_eq_true] at h
      · simp only [h1, ↓reduceIte, Bool.false_eq_true] at h
    · rintro ⟨x, y, hix, hjy, hg⟩
      have hix' : i.val = clockWidth r + (featureWidth q₁ q₂ + x.val) := congrArg Fin.val hix
      have h1 : clockWidth r + featureWidth q₁ q₂ ≤ i.val := by omega
      have h2 : clockWidth r ≤ j.val ∧ j.val < clockWidth r + featureWidth q₁ q₂ := by
        dsimp at hjy; omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hx : i.val - (clockWidth r + featureWidth q₁ q₂) = x.val := by omega
      have hy : j.val - clockWidth r = y.val := by dsimp at hjy; omega
      rw [hx, hy]; exact hg
  unfold Signs.graph compileSigns ClockedLayout.graph
  congr 1
  · funext i j; exact propext (hpos i j)
  · funext i j
    apply propext
    simp only [compileNeg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hpos]

private theorem clockCode_value {r : Nat} (t : Fin (2 ^ r)) (p : Bool) :
    binaryValue (GameDAG.clockCode t p) = 2 * t.val + if p then 1 else 0 := by
  unfold GameDAG.clockCode
  rw [binaryValue_encode, Nat.mod_eq_of_lt]
  have ht := t.isLt; rw [Nat.pow_succ]; cases p <;> simp <;> omega

private theorem clockCode_castSucc {r : Nat} (t : Fin (2 ^ r)) (p : Bool) (i : Fin r) :
    GameDAG.clockCode t p i.castSucc = binaryTranscript r t.val i := by
  rw [GameDAG.clockCode, binary_digit, binary_digit]
  have hi := i.isLt
  rw [show r + 1 - i.castSucc.val - 1 = (r - i.val - 1) + 1 by simp; omega,
    show r + 1 - i.castSucc.val = (r - i.val) + 1 by simp; omega, pow_succ', pow_succ']
  set M := 2 ^ (r - i.val)
  have hmod : (2 * t.val + if p then 1 else 0) % (2 * M) = 2 * (t.val % M) + if p then 1 else 0 := by
    have := Nat.mod_add_div t.val M
    have hlt : t.val % M < M := Nat.mod_lt _ (Nat.two_pow_pos _)
    cases p
    · rw [show (if false = true then 1 else 0) = 0 from rfl,
        show 2 * t.val + 0 = 2 * (t.val % M) + (2 * M) * (t.val / M) by linarith,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_zero]
    · rw [show (if true = true then 1 else 0) = 1 from rfl,
        show 2 * t.val + 1 = 2 * (t.val % M) + 1 + (2 * M) * (t.val / M) by linarith,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]; cases p <;> simp; omega

private theorem binaryTranscript_tape_eq {r : Nat} (c : Transcript (r + 1)) (hc : c (Fin.last r) = false) :
    binaryTranscript r (binaryValue c / 2) = fun i : Fin r => c i.castSucc := by
  have hlt : binaryValue c / 2 < 2 ^ r := by have := binary_bound c; rw [Nat.pow_succ] at this; omega
  have heven : binaryValue c = 2 * (binaryValue c / 2) := by
    have hlast : c (Fin.last r) = decide (1 ≤ binaryValue c % 2) := by
      have := binary_digit (r + 1) (binaryValue c) (Fin.last r)
      rw [encode_binaryValue] at this
      simpa using this
    rw [hc] at hlast
    have hmod : binaryValue c % 2 = 0 := by simp at hlast; omega
    omega
  funext i
  rw [← clockCode_castSucc ⟨binaryValue c / 2, hlt⟩ false i]
  have h2 : GameDAG.clockCode ⟨binaryValue c / 2, hlt⟩ false = c := by
    unfold GameDAG.clockCode; simp [← heven, encode_binaryValue]
  rw [h2]

private def expEncode (G : SuccinctGame) (rec : GameDAG.GameRecord G.r G.a₁ G.a₂) :
    Transcript (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) :=
  ClockedLayout.assemble (GameDAG.clockCode rec.tape false)
    (fun j : Fin (featureWidth G.q₁ G.q₂) =>
      if h0 : j.val = 0 then true
      else if h : j.val < 1 + G.q₁ then G.toGame.question₁ rec.tape ⟨j.val - 1, by omega⟩
      else G.toGame.question₂ rec.tape ⟨j.val - (1 + G.q₁), by have := j.isLt; simp only [featureWidth] at this; omega⟩)
    (fun i : Fin (replyWidth G.a₁ G.a₂) =>
      if h : i.val < 2 * G.a₁ then
        dualRail rec.reply₁ (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
      else
        dualRail rec.reply₂ (⟨(i.val - 2 * G.a₁) / 2, by have := i.isLt; simp only [replyWidth] at this; omega⟩,
          decide ((i.val - 2 * G.a₁) % 2 = 1)))

private def expSep (G : SuccinctGame) (tape : Fin (2 ^ G.r)) :
    Transcript (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) :=
  ClockedLayout.assemble (GameDAG.clockCode tape true) (fun _ => false) (fun _ => false)

private def expParse (G : SuccinctGame) (x : Transcript (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂)) :
    GameDAG.GameRecord G.r G.a₁ G.a₂ where
  tape := ⟨binaryValue (clock x) / 2, by have := binary_bound (clock x); rw [Nat.pow_succ] at this; omega⟩
  reply₁ j := x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by simp only [gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩
  reply₂ j := x ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by simp only [gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩

private theorem expOutput_iff (G : SuccinctGame) (x : Transcript (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂)) :
    (compileOutput G).eval x = true ↔ G.toGame.AcceptedRecord (expParse G x) ∧ x = expEncode G (expParse G x) := by
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
  have hclkLast : ∀ (t : Fin (2 ^ G.r)) (p : Bool), GameDAG.clockCode t p (Fin.last G.r) = p := by
    intro t p; rw [GameDAG.clockCode, binary_digit]; simp [Nat.add_mod]; cases p <;> decide
  rw [compileOutput_eval_iff]
  constructor
  · rintro ⟨hp, hf, hq1, hq2, ha1, ha2, hacc⟩
    have htape := binaryTranscript_tape_eq (clock x) hp
    refine ⟨by
      unfold AcceptedRecord SuccinctGame.toGame expParse; dsimp only
      have ht' : binaryTranscript G.r (binaryValue (clock x) / 2) = fun i : Fin G.r => x ⟨i.val, by omega⟩ := htape
      rw [ht']; exact hacc, funext fun k => ?_⟩
    have hk := k.isLt
    by_cases h1 : k.val < G.r + 1
    · have ek : k = (⟨k.val, h1⟩ : Fin (clockWidth G.r)).castAdd _ := Fin.ext rfl
      rw [ek]; change clock x _ = clock (expEncode G (expParse G x)) _
      rw [expEncode, clock_assemble]
      by_cases hr : k.val < G.r
      · have := clockCode_castSucc (expParse G x).tape false ⟨k.val, hr⟩
        rw [show (⟨k.val, h1⟩ : Fin (G.r + 1)) = (⟨k.val, hr⟩ : Fin G.r).castSucc from rfl, this]
        exact (congrFun htape ⟨k.val, hr⟩).symm
      · rw [show (⟨k.val, h1⟩ : Fin (G.r + 1)) = Fin.last G.r from Fin.ext (by dsimp [Fin.last]; omega), hclkLast]
        exact hp
    · by_cases h2 : k.val < G.r + 2 + G.q₁ + G.q₂
      · have ek : k = ((⟨k.val - (G.r + 1), by simp [featureWidth]; omega⟩ : Fin (featureWidth G.q₁ G.q₂)).castAdd _).natAdd (clockWidth G.r) :=
          Fin.ext (by simp [clockWidth]; omega)
        rw [ek]; change features x _ = features (expEncode G (expParse G x)) _
        rw [expEncode, features_assemble]
        by_cases hfl : k.val = G.r + 1
        · have hz : k.val - (G.r + 1) = 0 := by omega
          simp only [hz, ↓reduceDIte]
          exact (congrArg x (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd, clockWidth, Nat.add_zero]))).trans hf
        · by_cases hfq1 : k.val - (G.r + 1) < 1 + G.q₁
          · simp only [show k.val - (G.r + 1) ≠ 0 by omega, hfq1, ↓reduceDIte,
              SuccinctGame.toGame, expParse, htape]
            have e : features x ⟨k.val - (G.r + 1), by simp only [featureWidth]; omega⟩ = x ⟨G.r + 2 + (k.val - (G.r + 2)), by omega⟩ :=
              congrArg x (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd, clockWidth]; omega))
            have ej : (⟨k.val - (G.r + 1) - 1, by omega⟩ : Fin G.q₁) = ⟨k.val - (G.r + 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ej]; exact e.trans (hq1 ⟨k.val - (G.r + 2), by omega⟩)
          · simp only [show k.val - (G.r + 1) ≠ 0 by omega, hfq1, ↓reduceDIte,
              SuccinctGame.toGame, expParse, htape]
            have e : features x ⟨k.val - (G.r + 1), by simp only [featureWidth]; omega⟩ = x ⟨G.r + 2 + G.q₁ + (k.val - (G.r + 2 + G.q₁)), by omega⟩ :=
              congrArg x (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_castAdd, clockWidth]; omega))
            have ej : (⟨k.val - (G.r + 1) - (1 + G.q₁), by omega⟩ : Fin G.q₂) = ⟨k.val - (G.r + 2 + G.q₁), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ej]; exact e.trans (hq2 ⟨k.val - (G.r + 2 + G.q₁), by omega⟩)
      · set d := k.val - (G.r + 2 + G.q₁ + G.q₂)
        have ek : k = ((⟨d, by simp [replyWidth]; omega⟩ : Fin (replyWidth G.a₁ G.a₂)).natAdd _).natAdd (clockWidth G.r) :=
          Fin.ext (by simp [clockWidth, featureWidth, d]; omega)
        rw [ek]; change replies x _ = replies (expEncode G (expParse G x)) _
        rw [expEncode, replies_assemble]
        by_cases hd1 : d < 2 * G.a₁
        · simp only [hd1, ↓reduceDIte, dualRail, expParse]
          by_cases hodd : d % 2 = 1
          · simp only [hodd, decide_true, ↓reduceIte]
            exact (congrArg x (Fin.ext (by simp [clockWidth, featureWidth, d]; omega))).trans (ha1 ⟨d / 2, by omega⟩)
          · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp [clockWidth, featureWidth, d]; omega))
        · simp only [hd1, ↓reduceDIte, dualRail, expParse]
          by_cases hodd : (d - 2 * G.a₁) % 2 = 1
          · simp only [hodd, decide_true, ↓reduceIte]
            exact (congrArg x (Fin.ext (by simp [clockWidth, featureWidth, d]; omega))).trans (ha2 ⟨(d - 2 * G.a₁) / 2, by omega⟩)
          · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact congrArg x (Fin.ext (by simp [clockWidth, featureWidth, d]; omega))
  · rintro ⟨ha, hx⟩
    generalize hrec : expParse G x = rec at ha hx ⊢
    subst hx
    have hclk : ∀ i : Fin G.r, expEncode G rec ⟨i.val, by omega⟩ = binaryTranscript G.r rec.tape.val i := fun i => by
      change clock (expEncode G rec) i.castSucc = _; rw [expEncode, clock_assemble, clockCode_castSucc]
    have hfeat : ∀ j : Fin (featureWidth G.q₁ G.q₂),
        expEncode G rec ⟨G.r + 1 + j.val, by have := j.isLt; simp only [featureWidth] at this; omega⟩ = features (expEncode G rec) j := fun _ => rfl
    have hrep : ∀ i : Fin (replyWidth G.a₁ G.a₂),
        expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + i.val, by have := i.isLt; simp only [replyWidth] at this; omega⟩ = replies (expEncode G rec) i := fun i =>
      congrArg (expEncode G rec) (Fin.ext (by simp only [Fin.val_natAdd, clockWidth, featureWidth]; omega))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change clock (expEncode G rec) (Fin.last G.r) = false; rw [expEncode, clock_assemble, hclkLast]
    · exact (hfeat ⟨0, by simp only [featureWidth]; omega⟩).trans (by simp [expEncode])
    · intro j
      have e1 : expEncode G rec ⟨G.r + 2 + j.val, by omega⟩ = expEncode G rec ⟨G.r + 1 + (1 + j.val), by omega⟩ :=
        congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
      rw [e1, hfeat ⟨1 + j.val, by simp only [featureWidth]; omega⟩]
      simp only [expEncode, features_assemble, SuccinctGame.toGame, show 1 + j.val ≠ 0 by omega,
        show 1 + j.val < 1 + G.q₁ by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact congrArg (G.question₁ j).eval (funext fun i => (hclk i).symm)
    · intro j
      have e1 : expEncode G rec ⟨G.r + 2 + G.q₁ + j.val, by omega⟩ = expEncode G rec ⟨G.r + 1 + (1 + G.q₁ + j.val), by omega⟩ :=
        congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
      rw [e1, hfeat ⟨1 + G.q₁ + j.val, by simp only [featureWidth]; omega⟩]
      simp only [expEncode, features_assemble, SuccinctGame.toGame, show 1 + G.q₁ + j.val ≠ 0 by omega,
        show ¬ 1 + G.q₁ + j.val < 1 + G.q₁ by omega, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      exact congrArg (G.question₂ j).eval (funext fun i => (hclk i).symm)
    · intro j
      dsimp only
      have e1 : expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val + 1, by omega⟩ =
          expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + (2 * j.val + 1), by omega⟩ :=
        congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
      rw [e1, hrep ⟨2 * j.val + 1, by simp only [replyWidth]; omega⟩, hrep ⟨2 * j.val, by simp only [replyWidth]; omega⟩]
      simp [expEncode, dualRail, show 2 * j.val + 1 < 2 * G.a₁ by omega,
        show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    · intro j
      dsimp only
      have e1 : expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val + 1, by omega⟩ =
          expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * j.val + 1), by omega⟩ :=
        congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
      have e2 : expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩ =
          expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * j.val), by omega⟩ :=
        congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
      rw [e1, hrep ⟨2 * G.a₁ + 2 * j.val + 1, by simp only [replyWidth]; omega⟩]
      rw [e2, hrep ⟨2 * G.a₁ + 2 * j.val, by simp only [replyWidth]; omega⟩]
      simp [expEncode, dualRail, show ¬ 2 * G.a₁ + 2 * j.val + 1 < 2 * G.a₁ by omega,
        show ¬ 2 * G.a₁ + 2 * j.val < 2 * G.a₁ by omega,
        show 2 * G.a₁ + 2 * j.val + 1 - 2 * G.a₁ = 2 * j.val + 1 by omega,
        show 2 * G.a₁ + 2 * j.val - 2 * G.a₁ = 2 * j.val by omega,
        show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]
    · have ht : (fun j : Fin G.r => expEncode G rec ⟨j.val, by omega⟩) = binaryTranscript G.r rec.tape.val := funext hclk
      have hr1 : (fun j : Fin G.a₁ => expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by omega⟩) = rec.reply₁ :=
        funext fun j => by rw [hrep ⟨2 * j.val, by simp only [replyWidth]; omega⟩]; simp [expEncode, dualRail]
      have hr2 : (fun j : Fin G.a₂ => expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩) = rec.reply₂ :=
        funext fun j => by
          have e : expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by omega⟩ =
              expEncode G rec ⟨G.r + 2 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * j.val), by omega⟩ :=
            congrArg (expEncode G rec) (Fin.ext (by dsimp only; omega))
          rw [e, hrep ⟨2 * G.a₁ + 2 * j.val, by simp only [replyWidth]; omega⟩]
          simp [expEncode, dualRail, show ¬ 2 * G.a₁ + 2 * j.val < 2 * G.a₁ by omega,
            show 2 * G.a₁ + 2 * j.val - 2 * G.a₁ = 2 * j.val by omega]
      rw [ht, hr1, hr2]; exact ha

private theorem expOutput_encode (G : SuccinctGame) (rec : GameDAG.GameRecord G.r G.a₁ G.a₂)
    (ha : G.toGame.AcceptedRecord rec) : (compileOutput G).eval (expEncode G rec) = true := by
  have hp : expParse G (expEncode G rec) = rec := by
    cases rec with | mk t r1 r2 =>
    unfold expParse
    congr 1
    · apply Fin.ext; dsimp only; simp [expEncode, clockCode_value]
    · funext j
      have e : expEncode G ⟨t, r1, r2⟩ ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * j.val, by simp only [gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩ =
          replies (expEncode G ⟨t, r1, r2⟩) ⟨2 * j.val, by simp only [replyWidth]; omega⟩ :=
        congrArg _ (Fin.ext (by simp only [Fin.val_natAdd, clockWidth, featureWidth]; omega))
      rw [e]; simp [expEncode, dualRail]
    · funext j
      have e : expEncode G ⟨t, r1, r2⟩ ⟨G.r + 2 + G.q₁ + G.q₂ + 2 * G.a₁ + 2 * j.val, by simp only [gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩ =
          replies (expEncode G ⟨t, r1, r2⟩) ⟨2 * G.a₁ + 2 * j.val, by simp only [replyWidth]; omega⟩ :=
        congrArg _ (Fin.ext (by simp only [Fin.val_natAdd, clockWidth, featureWidth]; omega))
      rw [e, expEncode, replies_assemble]
      simp [dualRail, show ¬ 2 * G.a₁ + 2 * j.val < 2 * G.a₁ by omega,
        show 2 * G.a₁ + 2 * j.val - 2 * G.a₁ = 2 * j.val by omega]
  exact (expOutput_iff G _).mpr ⟨by rw [hp]; exact ha, by rw [hp]⟩

private theorem expOutput_sep (G : SuccinctGame) (t : Fin (2 ^ G.r)) :
    (compileOutput G).eval (expSep G t) = false := by
  cases h : (compileOutput G).eval (expSep G t) with
  | false => rfl
  | true =>
    have hp := ((compileOutput_eval_iff G _).mp h).1
    change clock (expSep G t) (Fin.last G.r) = false at hp
    rw [expSep, clock_assemble, GameDAG.clockCode, binary_digit] at hp
    simp [Nat.add_mod] at hp

def compileGame_encoding (G : SuccinctGame) :
    GameRankEncoding (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂).graph (compileOutput G).eval G.toGame where
  bottom_zero := compileOutput_zero G
  top_zero := by
    have htop : run (topSystem (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂)) = fun _ => true :=
      funext fun i => (run_spec (topSystem (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂)) i).mpr trivial
    rw [htop]; exact compileOutput_ones G
  readRecord := expParse G
  recordAccepted x hx := ((expOutput_iff G x).mp hx).1
  recordsOrdered := by
    intro x y hx hy hc hne
    rw [compileSigns_graph] at hc
    obtain ⟨hcx, _, hrx⟩ := (ClockedLayout.compatible_iff _ _ _).mp hc
    have ex := ((expOutput_iff G x).mp hx).2
    have ey := ((expOutput_iff G y).mp hy).2
    rw [ex, ey] at hcx hrx
    simp only [expEncode, clock_assemble, clockCode_value, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcx
    have hbit : ∀ (m : Nat) (c : Bool), (2 * m + if c then 1 else 0) / 2 = m ∧
        decide ((2 * m + if c then 1 else 0) % 2 = 1) = c := fun m c => by cases c <;> simp; omega
    have hrep : G.toGame.ReplyConsistent (expParse G x) (expParse G y) := by
      constructor
      · intro hq
        apply (dualRail_no_drop_iff _ _).mp
        intro ⟨j, c⟩ hj
        have hlt : 2 * j.val + (if c then 1 else 0) < 2 * G.a₁ := by cases c <;> simp; omega
        have hk := hrx ⟨2 * j.val + if c then 1 else 0, by simp [replyWidth]; omega⟩ ?_ ?_
        · simp only [expEncode, replies_assemble, hlt, ↓reduceDIte, (hbit j.val c).1, (hbit j.val c).2, Fin.eta] at hk
          exact hk
        · intro u hu
          simp only [expEncode, features_assemble]
          by_cases hu0 : u.val = 0
          · simp [hu0]
          · have hu1 : u.val < 1 + G.q₁ := by simp [explicitGuard, hu0, hlt] at hu; exact hu.2
            simp [hu0, hu1, congrFun hq ⟨u.val - 1, by omega⟩]
        · simp only [expEncode, replies_assemble, hlt, ↓reduceDIte, (hbit j.val c).1, (hbit j.val c).2, Fin.eta]
          exact hj
      · intro hq
        apply (dualRail_no_drop_iff _ _).mp
        intro ⟨j, c⟩ hj
        have hlt : ¬ 2 * G.a₁ + (2 * j.val + if c then 1 else 0) < 2 * G.a₁ := by omega
        have hk := hrx ⟨2 * G.a₁ + (2 * j.val + if c then 1 else 0), by simp [replyWidth]; cases c <;> simp; omega⟩ ?_ ?_
        · simp only [expEncode, replies_assemble, hlt, ↓reduceDIte, Nat.add_sub_cancel_left,
            (hbit j.val c).1, (hbit j.val c).2, Fin.eta] at hk
          exact hk
        · intro u hu
          simp only [expEncode, features_assemble]
          by_cases hu0 : u.val = 0
          · simp [hu0]
          · have hu2 : ¬ u.val < 1 + G.q₁ := by simp [explicitGuard, hu0, hlt] at hu; omega
            simp only [hu0, hu2, ↓reduceDIte]
            exact congrFun hq ⟨u.val - (1 + G.q₁), by have := u.isLt; simp only [featureWidth] at this; omega⟩
        · simp only [expEncode, replies_assemble, hlt, ↓reduceDIte, Nat.add_sub_cancel_left,
            (hbit j.val c).1, (hbit j.val c).2, Fin.eta]
          exact hj
    refine ⟨lt_of_le_of_ne (by change (expParse G x).tape.val ≤ _; omega) fun ht => ?_, hrep⟩
    have hreq : expParse G x = expParse G y := by
      have h1 := hrep.1 (congrArg G.toGame.question₁ ht)
      have h2 := hrep.2 (congrArg G.toGame.question₂ ht)
      cases hp1 : expParse G x; cases hp2 : expParse G y
      rw [hp1, hp2] at ht h1 h2; dsimp at ht h1 h2; rw [ht, h1, h2]
    exact hne (ex.trans ((congrArg (expEncode G) hreq).trans ey.symm))
  block rec p := if p then expSep G rec.tape else expEncode G rec
  blockLegal rec ha := by
    have hlt : binaryValue (clock (expEncode G rec)) < binaryValue (clock (expSep G rec.tape)) := by
      simp [expEncode, expSep, clockCode_value]
    have hc : Compatible (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂).graph (expEncode G rec) (expSep G rec.tape) := by
      rw [compileSigns_graph]
      refine (ClockedLayout.compatible_iff _ _ _).mpr ⟨hlt.le, fun he => (hlt.ne (congrArg binaryValue he)).elim, ?_⟩
      intro i hg _
      have := hg ⟨0, by simp [featureWidth]⟩ (by simp [explicitGuard])
      simp [expEncode, expSep] at this
    exact ⟨compatible_binary_lt hc (fun he => hlt.ne (congrArg (binaryValue ∘ clock) he)), hc,
      by simp [expOutput_encode G rec ha, compileOutput_zero],
      by simp [expOutput_sep G rec.tape, compileOutput_zero],
      fun _ _ _ _ => trivial⟩
  blocksOrdered := by
    intro a b _ _ hlt hr
    have hpair (p q : Bool) : Compatible (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂).graph
        (if p then expSep G a.tape else expEncode G a) (if q then expSep G b.tape else expEncode G b) := by
      rw [compileSigns_graph]
      have hcv : binaryValue (clock (if p then expSep G a.tape else expEncode G a)) <
          binaryValue (clock (if q then expSep G b.tape else expEncode G b)) := by
        change a.tape.val < b.tape.val at hlt
        cases p <;> cases q <;> simp [expSep, expEncode, clockCode_value] <;> omega
      refine (ClockedLayout.compatible_iff _ _ _).mpr ⟨hcv.le, fun he => (hcv.ne (congrArg binaryValue he)).elim, ?_⟩
      intro i hg hi
      cases p
      · cases q
        · simp only [Bool.false_eq_true, ↓reduceIte, expEncode, replies_assemble] at hi ⊢
          by_cases hi1 : i.val < 2 * G.a₁
          · rw [dite_eq_left hi1] at hi ⊢
            have hq : G.toGame.question₁ a.tape = G.toGame.question₁ b.tape := funext fun u => by
              have := hg ⟨1 + u.val, by simp [featureWidth]; omega⟩ (by simp [explicitGuard, hi1])
              simpa [expEncode] using this
            simpa [hr.1 hq] using hi
          · rw [dite_eq_right hi1] at hi ⊢
            have hq : G.toGame.question₂ a.tape = G.toGame.question₂ b.tape := funext fun u => by
              have := hg ⟨1 + G.q₁ + u.val, by simp only [featureWidth]; omega⟩ (by simp [explicitGuard, hi1])
              simpa [expEncode, show ¬ 1 + G.q₁ + u.val < 1 + G.q₁ by omega] using this
            simpa [hr.2 hq] using hi
        · have := hg ⟨0, by simp [featureWidth]⟩ (by simp [explicitGuard])
          simp [expEncode, expSep] at this
      · simp [expSep] at hi
    exact ⟨compatible_binary_lt (hpair true false) (fun he => by
      have := congrArg (binaryValue ∘ clock) he
      simp [expSep, expEncode, clockCode_value] at this
      change a.tape.val < b.tape.val at hlt; omega), hpair⟩

theorem compileGame_rank (G : SuccinctGame) (K M : Nat) (h : G.OptimalCount M) :
    IsRank (compileGame G K).signs.graph (compileGame G K).outputCircuit.eval
      (topSystem (compileGame G K).queries) (2 * M) := by
  let _ : Nonempty (Transcript G.a₁) := ⟨zeroTranscript G.a₁⟩
  let _ : Nonempty (Transcript G.a₂) := ⟨zeroTranscript G.a₂⟩
  exact (compileGame_encoding G).rank_eq_twice_optimum h

/-! ### Polynomial-time compiler via `BitEmit` -/

theorem compileGame_encode_eq (G : SuccinctGame) (K : Nat) :
    GlobalRankEncoding.encodeInstance (compileGame G K) =
      let q := gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂
      let tot := (compileGameBank G).gateCount
      unary q ++ encodeSigns (compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂) ++
      unary (tot + 1) ++ unary (q + tot) ++
      ((List.finRange G.q₁).flatMap fun j =>
        remapFormulaBits (remapWireNat q G.r (0 + GateBank.prefixGates G.question₁ j.val) tapeWireNat)
          (encodeFields fun i => encodeFormula ((G.question₁ j).gate i))) ++
      ((List.finRange G.q₂).flatMap fun j =>
        remapFormulaBits (remapWireNat q G.r (q1Total G + GateBank.prefixGates G.question₂ j.val) tapeWireNat)
          (encodeFields fun i => encodeFormula ((G.question₂ j).gate i))) ++
      remapFormulaBits (remapWireNat q (G.r + G.a₁ + G.a₂) (accBase G) (acceptWireNat G.r G.q₁ G.q₂ G.a₁))
        (encodeFields fun i => encodeFormula (G.accept.gate i)) ++
      encodeFormula (finalGameFormula G.r G.q₁ G.q₂ G.a₁ G.a₂ tot
        (fun j => ⟨q1OutNat G j, q1OutNat_lt G j⟩)
        (fun j => ⟨q2OutNat G j, q2OutNat_lt G j⟩)
        ⟨accOutNat G, accOutNat_lt G⟩) ++
      encodeNat K := by
  have henc : (compileGameBank G).encode =
      ((List.finRange G.q₁).flatMap fun j =>
        remapFormulaBits (remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) G.r (0 + GateBank.prefixGates G.question₁ j.val) tapeWireNat)
          (encodeFields fun i => encodeFormula ((G.question₁ j).gate i))) ++
      ((List.finRange G.q₂).flatMap fun j =>
        remapFormulaBits (remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) G.r (q1Total G + GateBank.prefixGates G.question₂ j.val) tapeWireNat)
          (encodeFields fun i => encodeFormula ((G.question₂ j).gate i))) ++
      remapFormulaBits (remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) (G.r + G.a₁ + G.a₂) (accBase G) (acceptWireNat G.r G.q₁ G.q₂ G.a₁))
        (encodeFields fun i => encodeFormula (G.accept.gate i)) := by
    unfold compileGameBank
    rw [GateBank.encode_append (wire := acceptWire G.r G.q₁ G.q₂ G.a₁ G.a₂) (wf := acceptWireNat G.r G.q₁ G.q₂ G.a₁) (hwf := fun _ => rfl),
      GateBank.encode_appendArray (wire := tapeWire G.r G.q₁ G.q₂ G.a₁ G.a₂) (wf := tapeWireNat) (hwf := fun _ => rfl),
      GateBank.encode_appendArray (wire := tapeWire G.r G.q₁ G.q₂ G.a₁ G.a₂) (wf := tapeWireNat) (hwf := fun _ => rfl),
      GateBank.encode_empty, GateBank.appendArray_gateCount', GateBank.appendArray_gateCount']
    simp only [GateBank.appendArray_gateCount', List.append_assoc, List.nil_append, GateBank.empty,
      q1Total, q2Total, accBase, Nat.zero_add, GateBank.prefixGates,
      List.take_of_length_le (show (List.finRange G.q₁).length ≤ G.q₁ by simp),
      List.take_of_length_le (show (List.finRange G.q₂).length ≤ G.q₂ by simp)]
  simp only [GlobalRankEncoding.encodeInstance, compileGame, compileOutput, GateBank.encode_pushOutput,
    henc, List.append_assoc]

private theorem encodeFormula_both_eq {w : Nat} (a b : UnboundedFormula (Fin w)) :
    encodeFormula (UnboundedFormula.both a b) = [true, false, false] ++ unary 2 ++ encodeFormula a ++ encodeFormula b := by
  simp [UnboundedFormula.both, encodeFormula, List.finRange_succ, List.append_assoc]

private theorem encodeFormula_agree_eq {w : Nat} (a b : UnboundedFormula (Fin w)) :
    encodeFormula (UnboundedFormula.agree a b) =
      [true, false, true] ++ unary 2 ++
        ([true, false, false] ++ unary 2 ++ encodeFormula a ++ encodeFormula b) ++
        ([true, false, false] ++ unary 2 ++ ([false, true, true] ++ encodeFormula a) ++ ([false, true, true] ++ encodeFormula b)) := by
  simp [UnboundedFormula.agree, UnboundedFormula.either, UnboundedFormula.both, encodeFormula, List.finRange_succ, List.append_assoc]

private theorem encodeFormula_xor_eq {w : Nat} (a b : UnboundedFormula (Fin w)) :
    encodeFormula (UnboundedFormula.xor a b) =
      [true, false, true] ++ unary 2 ++
        ([true, false, false] ++ unary 2 ++ ([false, true, true] ++ encodeFormula a) ++ encodeFormula b) ++
        ([true, false, false] ++ unary 2 ++ encodeFormula a ++ ([false, true, true] ++ encodeFormula b)) := by
  simp [UnboundedFormula.xor, UnboundedFormula.either, UnboundedFormula.both, encodeFormula, List.finRange_succ, List.append_assoc]

theorem compileGame_polytime :
    ∃ C : SATQueryCertificate.Generator,
      (∀ G K, C.generate (frame (encodeGame G) (encodeNat K)) =
        GlobalRankEncoding.encodeInstance (compileGame G K)) ∧
      (∀ G K, (GlobalRankEncoding.encodeInstance (compileGame G K)).length ≤
        C.queryClock.eval ((encodeGame G).length + 1 + (encodeGame G).length + (encodeNat K).length)) ∧
      (∀ G K, GlobalRankEncoding.Language (C.generate (frame (encodeGame G) (encodeNat K))) ↔
        ∃ M, G.OptimalCount M ∧ K ≤ 2 * M) := by
  let A := SuccinctGame × Nat
  let s : A → List Bool := fun p => frame (encodeGame p.1) (encodeNat p.2)
  obtain ⟨hGame, hK⟩ := TodaExistential.Timed.read_frame (s := s) (w := fun p => encodeGame p.1)
    (r := fun p => encodeNat p.2) (Writes.input s)
  let q1w : A → List Bool := fun p => frameWords (List.ofFn fun j => encodeCircuit (p.1.question₁ j))
  let q2w : A → List Bool := fun p => frameWords (List.ofFn fun j => encodeCircuit (p.1.question₂ j))
  let accw : A → List Bool := fun p => encodeCircuit p.1.accept
  let tail5 : A → List Bool := fun p => frame (q1w p) (frame (q2w p) (accw p))
  let tail4 : A → List Bool := fun p => unary p.1.a₂ ++ tail5 p
  let tail3 : A → List Bool := fun p => unary p.1.a₁ ++ tail4 p
  let tail2 : A → List Bool := fun p => unary p.1.q₂ ++ tail3 p
  let tail1 : A → List Bool := fun p => unary p.1.q₁ ++ tail2 p
  obtain ⟨hr, r1⟩ := Writes.splitUnary (s := s) (n := fun p => p.1.r) (w := tail1)
    (hGame.eq fun _ => by simp only [encodeGame, tail1, tail2, tail3, tail4, tail5, q1w, q2w, accw, List.append_assoc])
  obtain ⟨hq1, r2⟩ := Writes.splitUnary (s := s) (n := fun p => p.1.q₁) (w := tail2) r1
  obtain ⟨hq2, r3⟩ := Writes.splitUnary (s := s) (n := fun p => p.1.q₂) (w := tail3) r2
  obtain ⟨ha1, r4⟩ := Writes.splitUnary (s := s) (n := fun p => p.1.a₁) (w := tail4) r3
  obtain ⟨ha2, r5⟩ := Writes.splitUnary (s := s) (n := fun p => p.1.a₂) (w := tail5) r4
  obtain ⟨hQ1fw, r6⟩ := TodaExistential.Timed.read_frame (s := s) (w := q1w) (r := fun p => frame (q2w p) (accw p)) r5
  obtain ⟨hQ2fw, hAccCode⟩ := TodaExistential.Timed.read_frame (s := s) (w := q2w) (r := accw) r6
  let qFn : A → Nat := fun p => gameQueries p.1.r p.1.q₁ p.1.q₂ p.1.a₁ p.1.a₂
  have htwo := Counts.constant s 2
  have hone := Counts.constant s 1
  have hq : Counts s qFn :=
    ((hr.add hone).add (((hone.add hq1).add hq2).add ((htwo.mul ha1).add (htwo.mul ha2)))).same fun _ => rfl
  have hSigns : Writes s (fun p => encodeSigns (compileSigns p.1.r p.1.q₁ p.1.q₂ p.1.a₁ p.1.a₂)) := by
    let q2 := fun p => qFn p * qFn p
    have rQ := hq.row q2; have rR := hr.row q2; have rQ1 := hq1.row q2; have rQ2 := hq2.row q2; have rA1 := ha1.row q2
    have col := Counts.column s q2; have ci := col.div rQ; have cj := col.mod rQ
    have cc := rR.add (Counts.constant _ 1); have ccf := cc.add (((Counts.constant _ 1).add rQ1).add rQ2)
    have hposRaw : Tests (rowInput s q2) (fun z =>
        compilePos z.1.1.r z.1.1.q₁ z.1.1.q₂ z.1.1.a₁ z.1.1.a₂
          (finProdFinEquiv.symm z.2).1.val (finProdFinEquiv.symm z.2).2.val) := by
      have jc := cj.sub cc; have icf := ci.sub ccf
      have g0 := jc.equal (Counts.constant _ 0)
      have g1 := ((Counts.constant _ 1).le jc).and (jc.lt ((Counts.constant _ 1).add rQ1))
      have g2 := ((Counts.constant _ 1).add rQ1).le jc
      exact ((ccf.le ci).cond (((cc.le cj).and (cj.lt ccf)).cond
        (g0.or ((icf.lt ((Counts.constant _ 2).mul rA1)).cond g1 g2)) (Tests.fixed _ false))
        (Tests.fixed _ false)).same fun z => by
        simp [compilePos, clockWidth, featureWidth, finProdFinEquiv]; rfl
    have hnegRaw : Tests (rowInput s q2) (fun z =>
        compileNeg z.1.1.r z.1.1.q₁ z.1.1.q₂ z.1.1.a₁ z.1.1.a₂
          (finProdFinEquiv.symm z.2).1.val (finProdFinEquiv.symm z.2).2.val) :=
      (((cj.lt cc).and (ci.lt ccf)).or hposRaw).same fun _ => rfl
    exact encodeSigns_writes hq _
      (((cj.lt ci).cond hposRaw (Tests.fixed _ false)).same fun z => by
        simp only [compileSigns, finProdFinEquiv, Equiv.coe_fn_symm_mk]
        by_cases h : z.2.val % qFn z.1 < z.2.val / qFn z.1 <;> simp [h])
      (((cj.lt ci).cond hnegRaw (Tests.fixed _ false)).same fun z => by
        simp only [compileSigns, finProdFinEquiv, Equiv.coe_fn_symm_mk]
        by_cases h : z.2.val % qFn z.1 < z.2.val / qFn z.1 <;> simp [h])
  have hq1Cell : Writes (rowInput s fun p => p.1.q₁) (fun z => encodeCircuit (z.1.1.question₁ z.2)) :=
    frameWords_nth (k := fun z : Rows (fun p : A => p.1.q₁) => z.1.1.q₁)
      (xs := fun z j => encodeCircuit (z.1.1.question₁ j)) (hQ1fw.row _) (fun z => z.2) (Counts.column s _)
  have hq2Cell : Writes (rowInput s fun p => p.1.q₂) (fun z => encodeCircuit (z.1.1.question₂ z.2)) :=
    frameWords_nth (k := fun z : Rows (fun p : A => p.1.q₂) => z.1.1.q₂)
      (xs := fun z j => encodeCircuit (z.1.1.question₂ j)) (hQ2fw.row _) (fun z => z.2) (Counts.column s _)
  obtain ⟨hq1GC, hq1Rest⟩ := Writes.splitUnary (n := fun z : Rows (fun p : A => p.1.q₁) => (z.1.1.question₁ z.2).gateCount)
    (w := fun z => unary (z.1.1.question₁ z.2).output.val ++ encodeFields fun i => encodeFormula ((z.1.1.question₁ z.2).gate i))
    (hq1Cell.eq fun _ => encodeCircuit_gates _)
  obtain ⟨hq1OutRaw, hq1GatesRaw⟩ := Writes.splitUnary (n := fun z : Rows (fun p : A => p.1.q₁) => (z.1.1.question₁ z.2).output.val)
    (w := fun z => encodeFields fun i => encodeFormula ((z.1.1.question₁ z.2).gate i)) hq1Rest
  obtain ⟨hq2GC, hq2Rest⟩ := Writes.splitUnary (n := fun z : Rows (fun p : A => p.1.q₂) => (z.1.1.question₂ z.2).gateCount)
    (w := fun z => unary (z.1.1.question₂ z.2).output.val ++ encodeFields fun i => encodeFormula ((z.1.1.question₂ z.2).gate i))
    (hq2Cell.eq fun _ => encodeCircuit_gates _)
  obtain ⟨hq2OutRaw, hq2GatesRaw⟩ := Writes.splitUnary (n := fun z : Rows (fun p : A => p.1.q₂) => (z.1.1.question₂ z.2).output.val)
    (w := fun z => encodeFields fun i => encodeFormula ((z.1.1.question₂ z.2).gate i)) hq2Rest
  have prefixSum : ∀ {n : A → Nat} {g : ∀ p, Fin (n p) → Nat},
      Counts (rowInput s n) (fun z => g z.1 z.2) →
      Counts (rowInput s n) (fun z => ((List.finRange (n z.1)).take z.2.val |>.map (g z.1)).sum) := by
    intro n g hg
    let len := fun z : Rows n => z.2.val
    have elem : Counts (rowInput (rowInput s n) len)
        (fun w => g w.1.1 ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩) :=
      hg.pull (fun w : Rows len => ⟨w.1.1, ⟨w.2.val, w.2.isLt.trans w.1.2.isLt⟩⟩)
        ((Counts.column _ _).unary.append ((Writes.input s).row n |>.row len))
    exact ((Counts.column s n).sum _ elem).same fun z => by
      have ht : (List.finRange (n z.1)).take z.2.val =
          (List.finRange z.2.val).map fun i => ⟨i.val, i.isLt.trans z.2.isLt⟩ := by
        apply List.ext_getElem (by simp [z.2.isLt.le]); intro i _ _; simp
      rw [ht, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  have hq1Base := prefixSum (g := fun p j => (p.1.question₁ j).gateCount) hq1GC
  have hq2Pref := prefixSum (g := fun p j => (p.1.question₂ j).gateCount) hq2GC
  have hq1Tot : Counts s (fun p => q1Total p.1) := (hq1.sum _ hq1GC).same fun p => by
    unfold q1Total GateBank.prefixGates; rw [List.take_of_length_le (by simp), ← List.ofFn_eq_map, List.sum_ofFn]
  have hq2Tot : Counts s (fun p => q2Total p.1) := (hq2.sum _ hq2GC).same fun p => by
    unfold q2Total GateBank.prefixGates; rw [List.take_of_length_le (by simp), ← List.ofFn_eq_map, List.sum_ofFn]
  have hq2Base : Counts (rowInput s fun p => p.1.q₂) (fun z => q2Base z.1.1 z.2.val) :=
    (hq1Tot.row _).add hq2Pref
  obtain ⟨hAccGC, hAccRest⟩ := Writes.splitUnary (s := s) (n := fun p : A => p.1.accept.gateCount)
    (w := fun p : A => unary p.1.accept.output.val ++ encodeFields fun i => encodeFormula (p.1.accept.gate i))
    (hAccCode.eq fun _ => encodeCircuit_gates _)
  obtain ⟨hAccOut, hAccGates⟩ := Writes.splitUnary (s := s) (n := fun p : A => p.1.accept.output.val)
    (w := fun p : A => encodeFields fun i => encodeFormula (p.1.accept.gate i)) hAccRest
  have hAccBase : Counts s (fun p => accBase p.1) := hq1Tot.add hq2Tot
  have hTot : Counts s (fun p => (compileGameBank p.1).gateCount) :=
    (hAccBase.add hAccGC).same fun p => (compileGameBank_gateCount p.1).symm
  have liftC : ∀ {B : Type} {t : B → List Bool} {f : B → Nat}, Counts t f → Counts (indexedWord t) fun v => f v.1 :=
    fun hf => hf.liftIndex
  have hQ1Gates : Writes s fun p => (List.finRange p.1.q₁).flatMap fun j =>
      remapFormulaBits (remapWireNat (qFn p) p.1.r (0 + GateBank.prefixGates p.1.question₁ j.val) tapeWireNat)
        (encodeFields fun i => encodeFormula ((p.1.question₁ j).gate i)) :=
    Writes.rows hq1 _ <| remapFormulaBits_writes hq1GatesRaw <| by
      have idx := Counts.index (rowInput s fun p : A => p.1.q₁)
      have rr := liftC (hr.row (fun p : A => p.1.q₁))
      have rq := liftC (hq.row (fun p : A => p.1.q₁))
      have rb := liftC hq1Base
      exact (Writes.branch (idx.lt rr) idx (rq.add (rb.add (idx.sub rr)))).eq fun v => by
        unfold remapWireNat tapeWireNat GateBank.prefixGates; simp only [Nat.zero_add]
        by_cases h : v.2 < v.1.1.1.r <;> simp [h, qFn]
  have hQ2Gates : Writes s fun p => (List.finRange p.1.q₂).flatMap fun j =>
      remapFormulaBits (remapWireNat (qFn p) p.1.r (q1Total p.1 + GateBank.prefixGates p.1.question₂ j.val) tapeWireNat)
        (encodeFields fun i => encodeFormula ((p.1.question₂ j).gate i)) :=
    Writes.rows hq2 _ <| remapFormulaBits_writes hq2GatesRaw <| by
      have idx := Counts.index (rowInput s fun p : A => p.1.q₂)
      have rr := liftC (hr.row (fun p : A => p.1.q₂))
      have rq := liftC (hq.row (fun p : A => p.1.q₂))
      have rb := liftC hq2Base
      exact (Writes.branch (idx.lt rr) idx (rq.add (rb.add (idx.sub rr)))).eq fun v => by
        unfold remapWireNat tapeWireNat GateBank.prefixGates
        dsimp only [q2Base, GateBank.prefixGates]
        by_cases h : v.2 < v.1.1.1.r <;> simp [h, qFn]
  have hAccGatesR : Writes s fun p =>
      remapFormulaBits (remapWireNat (qFn p) (p.1.r + p.1.a₁ + p.1.a₂) (accBase p.1)
        (acceptWireNat p.1.r p.1.q₁ p.1.q₂ p.1.a₁))
        (encodeFields fun i => encodeFormula (p.1.accept.gate i)) := by
    have idx := Counts.index s
    have rr := liftC hr; have rq1 := liftC hq1; have rq2 := liftC hq2
    have ra1 := liftC ha1; have ra2 := liftC ha2
    have rBase := (rr.add (Counts.constant _ 2)).add (rq1.add rq2)
    have awC : Counts (indexedWord s) (fun v => acceptWireNat v.1.1.r v.1.1.q₁ v.1.1.q₂ v.1.1.a₁ v.2) :=
      (Writes.branch (idx.lt rr) idx
        (Writes.branch (idx.lt (rr.add ra1))
          (rBase.add ((Counts.constant _ 2).mul (idx.sub rr)))
          ((rBase.add ((Counts.constant _ 2).mul ra1)).add ((Counts.constant _ 2).mul (idx.sub (rr.add ra1)))))).eq fun v => by
        unfold acceptWireNat; by_cases h1 : v.2 < v.1.1.r
        · simp [h1]
        · by_cases h2 : v.2 < v.1.1.r + v.1.1.a₁
          · simp [h1, h2, Nat.add_assoc]
          · simp [h1, h2, Nat.add_assoc]
    exact remapFormulaBits_writes hAccGates <|
      (Writes.branch (idx.lt ((rr.add ra1).add ra2)) awC
        ((liftC hq).add ((liftC hAccBase).add (idx.sub ((rr.add ra1).add ra2))))).eq fun v => by
        unfold remapWireNat; by_cases h : v.2 < v.1.1.r + v.1.1.a₁ + v.1.1.a₂ <;> simp [h, qFn]
  let wIn := fun {B : Type} {t : B → List Bool} {k : B → Nat} (hk : Counts t k) =>
    (Writes.fixed t [false, true, false]).append hk.unary
  let wNeg := fun {B : Type} {t : B → List Bool} {u : B → List Bool} (hu : Writes t u) =>
    (Writes.fixed t [false, true, true]).append hu
  let wBoth := fun {B : Type} {t : B → List Bool} {u v : B → List Bool} (hu : Writes t u) (hv : Writes t v) =>
    ((Writes.fixed t ([true, false, false] ++ unary 2)).append hu).append hv
  let wEither := fun {B : Type} {t : B → List Bool} {u v : B → List Bool} (hu : Writes t u) (hv : Writes t v) =>
    ((Writes.fixed t ([true, false, true] ++ unary 2)).append hu).append hv
  let wAgree := fun {B : Type} {t : B → List Bool} {u v : B → List Bool} (hu : Writes t u) (hv : Writes t v) =>
    wEither (wBoth hu hv) (wBoth (wNeg hu) (wNeg hv))
  let wXor := fun {B : Type} {t : B → List Bool} {u v : B → List Bool} (hu : Writes t u) (hv : Writes t v) =>
    wEither (wBoth (wNeg hu) hv) (wBoth hu (wNeg hv))
  have hq1Out : Counts (rowInput s fun p => p.1.q₁) (fun z => q1OutNat z.1.1 z.2) :=
    (Writes.branch (hq1OutRaw.lt (hr.row _)) hq1OutRaw ((hq.row _).add (hq1Base.add (hq1OutRaw.sub (hr.row _))))).eq fun z => by
      unfold q1OutNat remapWireNat tapeWireNat q1Base GateBank.prefixGates
      by_cases h : (z.1.1.question₁ z.2).output.val < z.1.1.r <;> simp [h, qFn]
  have hq2Out : Counts (rowInput s fun p => p.1.q₂) (fun z => q2OutNat z.1.1 z.2) :=
    (Writes.branch (hq2OutRaw.lt (hr.row _)) hq2OutRaw ((hq.row _).add (hq2Base.add (hq2OutRaw.sub (hr.row _))))).eq fun z => by
      unfold q2OutNat remapWireNat tapeWireNat q2Base GateBank.prefixGates
      by_cases h : (z.1.1.question₂ z.2).output.val < z.1.1.r <;> simp [h, qFn]
  have haccOut : Counts s (fun p => accOutNat p.1) := by
    have rBase := (hr.add htwo).add (hq1.add hq2)
    have awO : Counts s (fun p => acceptWireNat p.1.r p.1.q₁ p.1.q₂ p.1.a₁ p.1.accept.output.val) :=
      (Writes.branch (hAccOut.lt hr) hAccOut
        (Writes.branch (hAccOut.lt (hr.add ha1))
          (rBase.add (htwo.mul (hAccOut.sub hr)))
          ((rBase.add (htwo.mul ha1)).add (htwo.mul (hAccOut.sub (hr.add ha1)))))).eq fun p => by
        unfold acceptWireNat; by_cases h1 : p.1.accept.output.val < p.1.r
        · simp [h1]
        · by_cases h2 : p.1.accept.output.val < p.1.r + p.1.a₁
          · simp [h1, h2, Nat.add_assoc]
          · simp [h1, h2, Nat.add_assoc]
    exact (Writes.branch (hAccOut.lt ((hr.add ha1).add ha2)) awO
      (hq.add (hAccBase.add (hAccOut.sub ((hr.add ha1).add ha2))))).eq fun p => by
      unfold accOutNat remapWireNat; by_cases h : p.1.accept.output.val < p.1.r + p.1.a₁ + p.1.a₂ <;> simp [h, qFn]
  have hcQ1 := ((Writes.fixed s [true, false, false]).append hq1.unary).append
    (Writes.rows hq1 (fun p j => encodeFormula (UnboundedFormula.agree (α := Fin (qFn p + (compileGameBank p.1).gateCount))
        (.input ⟨p.1.r + 2 + j.val, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)
        (.input ⟨q1OutNat p.1 j, q1OutNat_lt p.1 j⟩)))
      (wAgree (wIn (((hr.row _).add (Counts.constant _ 2)).add (Counts.column s _))) (wIn hq1Out)
        |>.eq fun _ => by simp only [encodeFormula_agree_eq, encodeFormula, List.append_assoc]))
  have hcQ2 := ((Writes.fixed s [true, false, false]).append hq2.unary).append
    (Writes.rows hq2 (fun p j => encodeFormula (UnboundedFormula.agree (α := Fin (qFn p + (compileGameBank p.1).gateCount))
        (.input ⟨p.1.r + 2 + p.1.q₁ + j.val, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)
        (.input ⟨q2OutNat p.1 j, q2OutNat_lt p.1 j⟩)))
      (wAgree (wIn ((((hr.row _).add (Counts.constant _ 2)).add (hq1.row _)).add (Counts.column s _))) (wIn hq2Out)
        |>.eq fun _ => by simp only [encodeFormula_agree_eq, encodeFormula, List.append_assoc]))
  have hcA1 := ((Writes.fixed s [true, false, false]).append ha1.unary).append
    (Writes.rows ha1 (fun p j => encodeFormula (UnboundedFormula.xor (α := Fin (qFn p + (compileGameBank p.1).gateCount))
        (.input ⟨p.1.r + 2 + p.1.q₁ + p.1.q₂ + 2 * j.val, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)
        (.input ⟨p.1.r + 2 + p.1.q₁ + p.1.q₂ + 2 * j.val + 1, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)))
      (wXor (wIn (((((hr.row _).add (Counts.constant _ 2)).add (hq1.row _)).add (hq2.row _)).add ((Counts.constant _ 2).mul (Counts.column s _))))
        (wIn ((((((hr.row _).add (Counts.constant _ 2)).add (hq1.row _)).add (hq2.row _)).add ((Counts.constant _ 2).mul (Counts.column s _))).add (Counts.constant _ 1)))
        |>.eq fun _ => by simp only [encodeFormula_xor_eq, encodeFormula, List.append_assoc]))
  have hcA2 := ((Writes.fixed s [true, false, false]).append ha2.unary).append
    (Writes.rows ha2 (fun p j => encodeFormula (UnboundedFormula.xor (α := Fin (qFn p + (compileGameBank p.1).gateCount))
        (.input ⟨p.1.r + 2 + p.1.q₁ + p.1.q₂ + 2 * p.1.a₁ + 2 * j.val, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)
        (.input ⟨p.1.r + 2 + p.1.q₁ + p.1.q₂ + 2 * p.1.a₁ + 2 * j.val + 1, by simp only [qFn, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩)))
      (wXor (wIn ((((((hr.row _).add (Counts.constant _ 2)).add (hq1.row _)).add (hq2.row _)).add ((Counts.constant _ 2).mul (ha1.row _))).add ((Counts.constant _ 2).mul (Counts.column s _))))
        (wIn (((((((hr.row _).add (Counts.constant _ 2)).add (hq1.row _)).add (hq2.row _)).add ((Counts.constant _ 2).mul (ha1.row _))).add ((Counts.constant _ 2).mul (Counts.column s _))).add (Counts.constant _ 1)))
        |>.eq fun _ => by simp only [encodeFormula_xor_eq, encodeFormula, List.append_assoc]))
  have hcFinal := wBoth (wNeg (wIn hr)) (wBoth (wIn (hr.add hone)) (wBoth hcQ1 (wBoth hcQ2 (wBoth hcA1 (wBoth hcA2 (wIn haccOut))))))
  have hAll := (((((((hq.unary.append hSigns).append (hTot.add hone).unary).append (hq.add hTot).unary).append hQ1Gates).append hQ2Gates).append hAccGatesR).append hcFinal).append hK
  obtain ⟨C, hC⟩ := hAll
  have hExact : ∀ G K, C.generate (frame (encodeGame G) (encodeNat K)) =
      GlobalRankEncoding.encodeInstance (compileGame G K) := fun G K => by
    rw [hC (G, K), compileGame_encode_eq]
    dsimp only [wBoth, wNeg, wIn, qFn]
    unfold finalGameFormula
    simp only [encodeFormula_both_eq, encodeFormula, List.append_assoc]
  refine ⟨C, hExact, fun G K => ?_, fun G K => ?_⟩
  · have hlen := IndexedGenerator.output_length C (frame (encodeGame G) (encodeNat K))
    rw [hExact] at hlen
    simpa [frame, List.length_append, unary_length, Nat.add_assoc] using hlen
  · rw [hExact]
    unfold GlobalRankEncoding.Language GlobalRankEncoding.Accepts
    rw [GlobalRankEncoding.readInstance_encode]
    simp only [Option.some.injEq, exists_eq_left']
    have hM := G.optimalCount_spec
    have hrk := compileGame_rank G K G.optimalCount hM
    have htop : Respects (compileGame G K).signs.graph (topSystem (compileGame G K).queries) :=
      fun _ _ _ _ _ => trivial
    exact ⟨fun h => ⟨G.optimalCount, hM, hrk.2 K h⟩,
      fun ⟨M, hM', hle⟩ => rank_prefix (SuccinctGame.optimalCount_eq hM' ▸ hle) htop hrk.1⟩

end NPOracle.GameComplexity
