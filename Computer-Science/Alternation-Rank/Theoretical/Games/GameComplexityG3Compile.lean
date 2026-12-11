import Theoretical.Games.GameComplexityG3
import Theoretical.Games.GameComplexityG2
import Theoretical.Rank.ActualRankEncoding

/-! Circuit evaluation, size bounds, `MinRankInstance` round-trip, `skipFormulas`
prefix splitting, and polynomial-time `BitEmit` compilation of the G3 probe
wrappers (`compileProbeActual`, `compileProbeMinRank`, and no-last variants). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding _root_.NPOracle.ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier
open BitEmit

/-! ### 1. `MinRankInstance` round-trip and `MinRankAtLeast` equivalence -/

private theorem encodeCircuit_cast {n m : Nat} (h : n = m) (C : BooleanCircuit n) :
    encodeCircuit (cast (congrArg BooleanCircuit h) C) = encodeCircuit C := by
  subst h; rfl

theorem decodeLocalCircuits_encode (base k : Nat) (Cs : (i : Fin k) → BooleanCircuit (base + i.val)) :
    decodeLocalCircuits base k (List.ofFn fun i => encodeCircuit (Cs i)) = some Cs := by
  induction k generalizing base with
  | zero =>
    simp only [List.ofFn_zero, decodeLocalCircuits, Option.some.injEq]
    funext i; exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, decodeLocalCircuits]
    have h0 : readCircuit (base + 0) (encodeCircuit (Cs 0)) = some (Cs 0, []) := by
      simpa using readCircuit_encode (Cs 0) []
    let tl : (i : Fin k) → BooleanCircuit (base + 1 + i.val) :=
      fun i => cast (congrArg BooleanCircuit (by simp; omega : base + i.succ.val = base + 1 + i.val)) (Cs i.succ)
    have htl_enc : (List.ofFn fun i : Fin k => encodeCircuit (Cs i.succ)) =
        List.ofFn fun i : Fin k => encodeCircuit (tl i) := by
      congr 1; funext i; exact (encodeCircuit_cast (by simp; omega) (Cs i.succ)).symm
    rw [h0, htl_enc, ih (base + 1) tl]
    change some _ = some Cs; congr 1
    funext i; refine Fin.cases rfl (fun j => ?_) i
    dsimp [tl]; rw [cast_cast, cast_eq]

theorem readMinRank_encodeMinRank (I : MinRankInstance) :
    readMinRank (encodeMinRank I) = some I := by
  have hout : readCircuit I.queries (encodeCircuit I.outputCircuit) = some (I.outputCircuit, []) := by
    simpa using readCircuit_encode I.outputCircuit []
  let Cs : (i : Fin I.queries) → BooleanCircuit (0 + i.val) :=
    fun i => cast (by simp) (I.localCircuit i)
  have hcs : (List.ofFn fun i => encodeCircuit (I.localCircuit i)) =
      List.ofFn fun i => encodeCircuit (Cs i) := by
    congr 1; funext i; exact (encodeCircuit_cast (Nat.zero_add i.val).symm (I.localCircuit i)).symm
  unfold readMinRank encodeMinRank
  simp only [readUnary_encode, bind, Option.bind_some, readFrame_frame,
    read_frame_words, hcs, decodeLocalCircuits_encode, hout, List.isEmpty_nil, ↓reduceIte,
    readNat_encode, Option.pure_def, Option.some.injEq]
  cases I with | mk q loc out K =>
  congr 1; funext i; dsimp [Cs]; rw [cast_cast, cast_eq]

theorem minRankAtLeast_iff_optimal (I : MinRankInstance) {μ : Nat}
    (hμ : IsOptimalCertifiedRank I.system I.outputCircuit.eval μ) (K : Nat) :
    MinRankAtLeast I K ↔ K ≤ μ := by
  constructor
  · intro h
    obtain ⟨H, hRV, hrH⟩ := hμ.1
    exact hrH.2 K (h H hRV)
  · intro hle H hRV
    obtain ⟨l, hrl⟩ := rank_exists H I.outputCircuit.eval (Completion H I.system) completion_respects
    exact rank_prefix (hle.trans (hμ.2 H l hRV hrl)) completion_respects hrl.1

/-! ### 2. Probe circuit correctness and polynomial size bounds -/

private theorem modeEqFormula_eval {w h : Nat} (hh : h ≤ w) (val : Nat) (x : Transcript w) :
    (modeEqFormula h hh val).eval x = true ↔
      ∀ t : Fin h, x ⟨t.val, by omega⟩ = binaryTranscript h val t := by
  simp only [modeEqFormula, UnboundedFormula.eval_all]
  refine forall_congr' fun t => ?_
  cases binaryTranscript h val t <;> simp

private theorem modeEqFormula_size {w h : Nat} (hh : h ≤ w) (val : Nat) :
    (modeEqFormula h hh val).size ≤ 1 + 2 * h := by
  refine (UnboundedFormula.size_all_le _ 2 fun t => ?_).trans (by omega)
  cases binaryTranscript h val t <;> simp

theorem probeWitnessSignsNoLast_graph {q : Nat} (G : Signs q) :
    (probeWitnessSignsNoLast G).graph = probeWitnessGraphNoLast G.graph := by
  unfold Signs.graph probeWitnessSignsNoLast probeWitnessGraphNoLast
  congr 1 <;> (funext i j; apply propext; dsimp only; split <;> [simp; (split <;> simp)])

theorem probeWitnessSigns_graph {q : Nat} (G : Signs q) :
    (probeWitnessSigns G).graph = probeWitnessGraph G.graph := by
  unfold Signs.graph probeWitnessSigns probeWitnessGraph
  congr 1 <;> (funext i j; apply propext; dsimp only; by_cases hi : i.val < probeWidth q + q
    <;> simp only [hi, ↓reduceDIte])
  · exact congrFun (congrFun (congrArg SignedDAG.pos (probeWitnessSignsNoLast_graph G)) ⟨i.val, hi⟩) j ▸ Iff.rfl
  · exact congrFun (congrFun (congrArg SignedDAG.neg (probeWitnessSignsNoLast_graph G)) ⟨i.val, hi⟩) j ▸ Iff.rfl

private theorem probeNoLastLocal_eval {q : Nat} (G : Signs q) (k : Fin (probeWidth q + q))
    (p : Transcript k.val) :
    (probeNoLastLocal G k).eval p = true ↔ probeSystemNoLast G.graph k p := by
  let h := probeWidth q
  unfold probeNoLastLocal probeSystemNoLast
  by_cases hk : k.val < probeWidth q
  · simp [hk, BooleanCircuit.eval_constant]
  · simp only [hk, ↓reduceDIte, BooleanCircuit.eval_ofFormula,
      UnboundedFormula.rename_inputs_eval, probeCoreFormula, UnboundedFormula.eval_all,
      UnboundedFormula.eval_both, Bool.and_eq_true]
    dsimp only [probeCore]; rw [← forall_and]
    refine forall_congr' fun j => ?_
    have hm_iff : ∀ (isPos : Bool),
        (∀ t : Fin h, p ⟨t.val, by omega⟩ = binaryTranscript h (probeMode q (k.val - h) j.val isPos) t) ↔
          binaryValue (fun t : Fin h => p ⟨t.val, by omega⟩) = probeMode q (k.val - h) j.val isPos := by
      intro isPos
      have hlt : probeMode q (k.val - h) j.val isPos < 2 ^ h :=
        probeMode_lt q (k.val - h) j.val isPos (by omega) (by have := j.isLt; simp at this; omega)
      constructor
      · intro hall
        rw [show (fun t : Fin h => p ⟨t.val, by omega⟩) = binaryTranscript h (probeMode q (k.val - h) j.val isPos) from funext hall,
          binaryValue_encode, Nat.mod_eq_of_lt hlt]
      · intro heq t; rw [← heq, encode_binaryValue]
    constructor
    · rintro ⟨hp, hn⟩
      refine ⟨fun hpos hm => ?_, fun hneg hm => ?_⟩
      · simp only [Signs.graph] at hpos
        simp only [hpos, ↓reduceIte, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
          UnboundedFormula.eval_input, Bool.or_eq_true, Bool.not_eq_true'] at hp
        rcases hp with hne | hval
        · exact absurd ((modeEqFormula_eval (w := h + (k.val - h)) (h := h) (by omega) _
              (fun i : Fin (h + (k.val - h)) => p ⟨i.val, by have := i.isLt; dsimp [h] at this; omega⟩)).mpr ((hm_iff true).mpr hm)) (by
            rw [show (modeEqFormula h (by dsimp [h]; omega : h ≤ h + (k.val - h)) (probeMode q (k.val - h) j.val true)).eval
                (fun i : Fin (h + (k.val - h)) => p ⟨i.val, by have := i.isLt; dsimp [h] at this; omega⟩) = false from hne]; decide)
        · exact hval
      · simp only [Signs.graph] at hneg
        simp only [hneg, ↓reduceIte, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
          UnboundedFormula.eval_input, Bool.or_eq_true, Bool.not_eq_true'] at hn
        rcases hn with hne | hval
        · exact absurd ((modeEqFormula_eval (w := h + (k.val - h)) (h := h) (by omega) _
              (fun i : Fin (h + (k.val - h)) => p ⟨i.val, by have := i.isLt; dsimp [h] at this; omega⟩)).mpr ((hm_iff false).mpr hm)) (by
            rw [show (modeEqFormula h (by dsimp [h]; omega : h ≤ h + (k.val - h)) (probeMode q (k.val - h) j.val false)).eval
                (fun i : Fin (h + (k.val - h)) => p ⟨i.val, by have := i.isLt; dsimp [h] at this; omega⟩) = false from hne]; decide)
        · exact hval
    · rintro ⟨hp, hn⟩
      constructor
      · cases hpos : G.positive ⟨k.val - h, by omega⟩ j with
        | false => simp
        | true =>
          simp only [↓reduceIte, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
            UnboundedFormula.eval_input, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hme : (modeEqFormula (w := h + (k.val - h)) h (by dsimp [h]; omega) (probeMode q (k.val - h) j.val true)).eval
              (fun t => p ⟨t.val, by have := t.isLt; dsimp [h] at this; omega⟩) = true
          · exact Or.inr (hp hpos ((hm_iff true).mp ((modeEqFormula_eval (w := h + (k.val - h)) (h := h) _ _ _).mp hme)))
          · exact Or.inl (Bool.eq_false_iff.mpr hme)
      · cases hneg : G.negative ⟨k.val - h, by omega⟩ j with
        | false => simp
        | true =>
          simp only [↓reduceIte, UnboundedFormula.eval_either, UnboundedFormula.eval_neg,
            UnboundedFormula.eval_input, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hme : (modeEqFormula (w := h + (k.val - h)) h (by dsimp [h]; omega) (probeMode q (k.val - h) j.val false)).eval
              (fun t => p ⟨t.val, by have := t.isLt; dsimp [h] at this; omega⟩) = true
          · exact Or.inr (hn hneg ((hm_iff false).mp ((modeEqFormula_eval (w := h + (k.val - h)) (h := h) _ _ _).mp hme)))
          · exact Or.inl (Bool.eq_false_iff.mpr hme)

private theorem probeGatedOutput_eval {q : Nat} (g : BooleanCircuit q)
    (v : Transcript (probeWidth q + q)) :
    (probeGatedOutput g).eval v = true ↔
      (∀ t : Fin (probeWidth q), v ⟨t.val, by omega⟩ = false) ∧ g.eval (probeCoreBitsNoLast v) = true := by
  let h := probeWidth q
  unfold probeGatedOutput
  rw [GateBank.eval_pushOutput]
  simp only [UnboundedFormula.eval_both, UnboundedFormula.eval_input, Bool.and_eq_true]
  let B := (GateBank.empty (probeWidth q + q)).append (fun j : Fin q => ⟨probeWidth q + j.val, by omega⟩) g
  have hB := GateBank.eval_runs B v
  have hmode : (modeEqFormula h (by omega) 0).eval (B.eval v) = true ↔
      ∀ t : Fin h, v ⟨t.val, by omega⟩ = false := by
    rw [modeEqFormula_eval]
    refine forall_congr' fun t => ?_
    have e1 := hB.1 ⟨t.val, by omega⟩
    have e0 : binaryTranscript h 0 t = false := by
      rw [binary_digit]; simp [Nat.not_le.mpr (Nat.two_pow_pos _)]
    rw [e0]; exact ⟨fun ht => e1.symm.trans ht, fun ht => e1.trans ht⟩
  have hsub := GateBank.eval_append_sub (GateBank.empty (h + q)) (fun j : Fin q => ⟨h + j.val, by omega⟩) g v
    g.output.val g.output.isLt
  have hout : B.eval v ⟨h + g.output.val, by dsimp [B, GateBank.append, GateBank.empty]; have := g.output.isLt; omega⟩ =
      g.eval (probeCoreBitsNoLast v) := by
    refine (congrArg (B.eval v) (Fin.ext ?_)).trans hsub
    unfold remapWireNat; simp only [GateBank.empty]
    by_cases ho : g.output.val < q <;> simp [ho]; omega
  exact and_congr hmode (by rw [hout])

theorem compileProbeNoLastActual_spec (I : GlobalRankEncoding.Instance) :
    (compileProbeNoLastActual I).signs.graph = probeWitnessGraphNoLast I.signs.graph ∧
    (compileProbeNoLastActual I).system = probeSystemNoLast I.signs.graph ∧
    (compileProbeNoLastActual I).outputCircuit.eval = probeOuterOutput I.outputCircuit.eval := by
  refine ⟨probeWitnessSignsNoLast_graph I.signs, funext fun k => funext fun p => propext (probeNoLastLocal_eval I.signs k p),
    funext fun v => Bool.eq_iff_iff.mpr ?_⟩
  let v' : Transcript (probeWidth I.queries + I.queries) := v
  exact (probeGatedOutput_eval I.outputCircuit v').trans (by simp [probeOuterOutput, List.all_eq_true, v'])

theorem compileProbeActual_spec (I : GlobalRankEncoding.Instance) :
    (compileProbeActual I).signs.graph = probeWitnessGraph I.signs.graph ∧
    (compileProbeActual I).system = probeSystem I.signs.graph I.outputCircuit.eval ∧
    (compileProbeActual I).outputCircuit.eval = lastNodeOutput := by
  refine ⟨probeWitnessSigns_graph I.signs, funext fun k => funext fun p => propext ?_,
    funext fun _ => rfl⟩
  revert p
  refine Fin.lastCases (motive := fun k => ∀ p : Transcript k.val,
      (compileProbeActual I).system k p ↔ probeSystem I.signs.graph I.outputCircuit.eval k p) ?_ ?_ k
  · intro p
    unfold ActualRankEncoding.Instance.system compileProbeActual probeSystem
    simp only [Fin.lastCases_last, Fin.val_last, lt_irrefl, ↓reduceDIte]
    exact probeGatedOutput_eval I.outputCircuit p
  · intro j p
    unfold ActualRankEncoding.Instance.system compileProbeActual probeSystem
    simp only [Fin.lastCases_castSucc, Fin.val_castSucc, j.isLt, ↓reduceDIte]
    exact probeNoLastLocal_eval I.signs j p

theorem compileProbeMinRank_isLastBit (I : GlobalRankEncoding.Instance) :
    (compileProbeMinRank I).IsLastBit :=
  ⟨Nat.succ_pos _, rfl⟩

theorem compileProbeMinRank_system (I : GlobalRankEncoding.Instance) :
    (compileProbeMinRank I).system = probeSystem I.signs.graph I.outputCircuit.eval :=
  (compileProbeActual_spec I).2.1

theorem compileProbeNoLastMinRank_spec (I : GlobalRankEncoding.Instance) :
    (compileProbeNoLastMinRank I).system = probeSystemNoLast I.signs.graph ∧
    (compileProbeNoLastMinRank I).outputCircuit.eval = probeOuterOutput I.outputCircuit.eval :=
  ⟨(compileProbeNoLastActual_spec I).2.1, (compileProbeNoLastActual_spec I).2.2⟩

theorem compileProbeActual_sizes (I : GlobalRankEncoding.Instance) :
    (∀ k, ((compileProbeActual I).localCircuit k).gateCount ≤ I.outputCircuit.gateCount + 1) ∧
    (∀ k, ((compileProbeActual I).localCircuit k).formulaNodes ≤
      I.outputCircuit.formulaNodes + 10 * (I.queries + 1) * (probeWidth I.queries + 1)) := by
  let h := probeWidth I.queries
  have hgOut : (probeGatedOutput I.outputCircuit).gateCount = I.outputCircuit.gateCount + 1 := by
    simp [probeGatedOutput, GateBank.pushOutput, GateBank.append, GateBank.empty]
  have hnOut : (probeGatedOutput I.outputCircuit).formulaNodes ≤ I.outputCircuit.formulaNodes + 2 * h + 3 := by
    unfold probeGatedOutput
    rw [GateBank.formulaNodes_pushOutput, GateBank.nodes_append]
    simp only [GateBank.nodes, GateBank.empty, total, List.finRange_zero, List.map_nil, List.sum_nil,
      Nat.zero_add, UnboundedFormula.size_both, UnboundedFormula.size_input]
    have hms := modeEqFormula_size (w := probeWidth I.queries + I.queries + (0 + I.outputCircuit.gateCount))
      (h := probeWidth I.queries) (by omega) 0
    simp only [GateBank.append]
    dsimp only [h]; omega
  constructor <;> intro k <;> refine Fin.lastCases ?_ ?_ k
  · simp [compileProbeActual, hgOut]
  · intro j; simp only [compileProbeActual, Fin.lastCases_castSucc, probeNoLastLocal]
    split <;> simp [BooleanCircuit.constant, BooleanCircuit.ofFormula]
  · simp only [compileProbeActual, Fin.lastCases_last]; dsimp only [h] at hnOut; nlinarith
  · intro j; simp only [compileProbeActual, Fin.lastCases_castSucc, probeNoLastLocal]
    split
    · simp only [BooleanCircuit.constant, BooleanCircuit.ofFormula, BooleanCircuit.formulaNodes, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, UnboundedFormula.size_literal]
      have h1 : 1 ≤ 10 * (I.queries + 1) * (probeWidth I.queries + 1) :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
      omega
    · simp only [BooleanCircuit.ofFormula, BooleanCircuit.formulaNodes, List.finRange_succ,
        List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        UnboundedFormula.rename_inputs_size]
      have hcf : (probeCoreFormula I.signs ⟨j.val - h, by have := j.isLt; dsimp [h]; omega⟩).size ≤ 1 + (j.val - h) * (4 * h + 11) := by
        refine (UnboundedFormula.size_all_le _ (4 * h + 11) fun t => ?_).trans (by dsimp [h]; omega)
        simp only [UnboundedFormula.size_both]
        have s1 := modeEqFormula_size (w := probeWidth I.queries + (j.val - probeWidth I.queries))
          (h := probeWidth I.queries) (by omega) (probeMode I.queries (j.val - probeWidth I.queries) t.val true)
        have s2 := modeEqFormula_size (w := probeWidth I.queries + (j.val - probeWidth I.queries))
          (h := probeWidth I.queries) (by omega) (probeMode I.queries (j.val - probeWidth I.queries) t.val false)
        cases hp1 : I.signs.positive ⟨j.val - probeWidth I.queries, by have := j.isLt; omega⟩ t <;>
          cases hn1 : I.signs.negative ⟨j.val - probeWidth I.queries, by have := j.isLt; omega⟩ t <;>
          simp only [↓reduceIte, Bool.false_eq_true, UnboundedFormula.size_either,
            UnboundedFormula.size_neg, UnboundedFormula.size_input, UnboundedFormula.size_literal,
            h] <;> omega
      have hjl : j.val - h ≤ I.queries := by have := j.isLt; dsimp [h]; omega
      have hmul : (j.val - h) * (4 * h + 11) ≤ I.queries * (4 * h + 11) := Nat.mul_le_mul_right _ hjl
      have h10 : 1 + I.queries * (4 * h + 11) ≤ 10 * (I.queries + 1) * (probeWidth I.queries + 1) := by
        dsimp only [h]; nlinarith [probeWidth_pos I.queries]
      have hcf' : (probeCoreFormula I.signs ⟨j.val - probeWidth I.queries, by have := j.isLt; omega⟩).size ≤
          10 * (I.queries + 1) * (probeWidth I.queries + 1) := hcf.trans ((Nat.add_le_add_left hmul 1).trans h10)
      omega

/-! ### 3. `skipFormulas` specification and `BitEmit` computability -/

private theorem consumeFormulaStep_zero (rem : List Bool) :
    consumeFormulaStep (false :: rem) = false :: rem := by
  simp [consumeFormulaStep, leadingOnes, show (false :: rem) = unary 0 ++ rem from rfl, first_ones]

private inductive ValidQueue : Nat → List Bool → Prop where
  | nil : ValidQueue 0 []
  | cons {n p : Nat} (f : UnboundedFormula (Fin n)) {rs : List Bool} :
      ValidQueue p rs → ValidQueue (p + 1) (encodeFormula f ++ rs)

private theorem validQueue_append {p q : Nat} {rs ss : List Bool}
    (hp : ValidQueue p rs) (hq : ValidQueue q ss) : ValidQueue (p + q) (rs ++ ss) := by
  induction hp with
  | nil => simpa using hq
  | cons f _ ih =>
    rw [List.append_assoc, Nat.add_right_comm]
    exact .cons f ih

private theorem validQueue_fields : ∀ (k : Nat) (ns : Fin k → Nat)
    (qs : ∀ i, UnboundedFormula (Fin (ns i))),
    ValidQueue k (encodeFields fun i => encodeFormula (qs i))
  | 0, _, _ => by simpa [encodeFields] using ValidQueue.nil
  | k + 1, ns, qs => by
    rw [encodeFields, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact .cons (qs 0) (validQueue_fields k (fun i => ns i.succ) (fun i => qs i.succ))

private theorem drop_four_add (a b c : Bool) (m : Nat) (u : List Bool) :
    (a :: b :: c :: (unary m ++ u)).drop (4 + m) = u := by
  rw [show 4 + m = m + 1 + 1 + 1 + 1 by omega]
  simp only [List.drop_succ_cons, List.drop_left' (unary_length m)]

private theorem consumeFormulaStep_valid {p : Nat} {rs : List Bool} (suf : List Bool)
    (hv : ValidQueue p rs) :
    ∃ p' rs', consumeFormulaStep (unary p ++ rs ++ suf) = unary p' ++ rs' ++ suf ∧
      ValidQueue p' rs' ∧
      (unary p' ++ rs' ++ suf).length ≤ (unary p ++ rs ++ suf).length := by
  have h1 : ∀ (a : Nat) (r : List Bool),
      leadingOnes (unary a ++ r) = a ∧ (unary a ++ r).drop (a + 1) = r := fun a r =>
    ⟨by simp [leadingOnes, first_ones], by rw [List.drop_left' (unary_length a)]⟩
  cases hv with
  | nil =>
    refine ⟨0, [], by simpa [unary] using consumeFormulaStep_zero suf, .nil, le_rfl⟩
  | @cons n p f rs hq =>
    cases f with
    | literal b =>
      refine ⟨p, rs, ?_, hq, by simp [encodeFormula, unary_length]; omega⟩
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.and_self, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero]
    | input i =>
      refine ⟨p, rs, ?_, hq, by simp [encodeFormula, unary_length]; omega⟩
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero]
      simp only [drop_four_add]
    | neg g =>
      refine ⟨p + 1, encodeFormula g ++ rs, ?_, .cons g hq, by simp [encodeFormula, unary_length]; omega⟩
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, List.drop_succ_cons, List.drop_zero]
    | @all k args | @any k args =>
      refine ⟨p + k, (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ rs, ?_,
        Nat.add_comm k p ▸ validQueue_append (validQueue_fields k (fun _ => n) args) hq,
        by simp [encodeFormula, unary_length]; omega⟩
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_self, Bool.false_eq_true, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero]
      simp only [drop_four_add]

private theorem consume_formula_exact {n : Nat} (p : UnboundedFormula (Fin n)) (m : Nat) (suf : List Bool) :
    ∃ t : Nat, t ≤ (encodeFormula p).length ∧
      consumeFormulaStep^[t] (unary (m + 1) ++ encodeFormula p ++ suf) = unary m ++ suf := by
  have h1 : ∀ (a : Nat) (r : List Bool),
      leadingOnes (unary a ++ r) = a ∧ (unary a ++ r).drop (a + 1) = r := fun a r =>
    ⟨by simp [leadingOnes, first_ones], by rw [List.drop_left' (unary_length a)]⟩
  induction p generalizing m suf with
  | literal b =>
    refine ⟨1, by simp [encodeFormula], ?_⟩
    simp only [Function.iterate_one, consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Bool.not_false, Bool.and_self, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero]
  | input i =>
    refine ⟨1, by simp [encodeFormula, unary_length], ?_⟩
    simp only [Function.iterate_one, consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero]
    simp only [drop_four_add]
  | neg p ih =>
    obtain ⟨t, ht, he⟩ := ih m suf
    refine ⟨t + 1, by simp [encodeFormula]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    have hs : consumeFormulaStep (unary (m + 1) ++ encodeFormula p.neg ++ suf) =
        unary (m + 1) ++ encodeFormula p ++ suf := by
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, encodeFormula, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_self, Bool.false_eq_true, List.drop_succ_cons, List.drop_zero]
    rw [hs, he]
  | @all k args ih | @any k args ih =>
    have hlist : ∀ (j : Nat) (xs : Fin j → UnboundedFormula (Fin n)) (u : List Bool),
        (∀ i : Fin j, ∀ m' u', ∃ t ≤ (encodeFormula (xs i)).length,
          consumeFormulaStep^[t] (unary (m' + 1) ++ encodeFormula (xs i) ++ u') = unary m' ++ u') →
        ∃ t ≤ ((List.finRange j).flatMap fun i => encodeFormula (xs i)).length,
          consumeFormulaStep^[t] (unary (m + j) ++ (List.finRange j).flatMap (fun i => encodeFormula (xs i)) ++ u) =
            unary m ++ u := by
      intro j; induction j with
      | zero => intro _ _ _; exact ⟨0, Nat.zero_le _, by simp⟩
      | succ j ihj =>
        intro xs u hxs
        obtain ⟨t1, ht1, he1⟩ := hxs 0 (m + j) ((List.finRange j).flatMap (fun i => encodeFormula (xs i.succ)) ++ u)
        obtain ⟨t2, ht2, he2⟩ := ihj (fun i => xs i.succ) u (fun i => hxs i.succ)
        refine ⟨t1 + t2, ?_, ?_⟩
        · rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append]
          exact Nat.add_le_add ht1 ht2
        · rw [Nat.add_comm t1 t2, Function.iterate_add_apply, List.finRange_succ, List.flatMap_cons,
            List.flatMap_map]
          have : m + (j + 1) = (m + j) + 1 := by omega
          rw [this]
          simp only [List.append_assoc] at he1 ⊢
          rw [he1]
          simpa [List.append_assoc] using he2
    obtain ⟨t, ht, he⟩ := hlist k args suf ih
    refine ⟨t + 1, ?_, ?_⟩
    · simp only [encodeFormula, List.length_append, List.length_cons, List.length_nil, unary_length]; omega
    rw [Function.iterate_succ_apply]
    have hs : ∀ tag : Bool,
        consumeFormulaStep (unary (m + 1) ++ (tag :: unary k ++ (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf)) =
          consumeFormulaStep (unary (m + 1) ++ (tag :: unary k ++ (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf)) := fun _ => rfl
    have hs' : ∀ tag : Bool,
        consumeFormulaStep (unary (m + 1) ++ ([true, false, tag] ++ (unary k ++ ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf)))) =
        unary (m + k) ++ (List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf := by
      intro tag
      simp only [consumeFormulaStep, List.append_assoc, (h1 _ _).1, (h1 _ _).2,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.cons_append,
        List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_self, Bool.false_eq_true, Nat.add_sub_cancel, List.drop_succ_cons, List.drop_zero, drop_four_add]
    clear hs
    first
      | (rw [show unary (m + 1) ++ encodeFormula (UnboundedFormula.all args) ++ suf =
            unary (m + 1) ++ ([true, false, false] ++ (unary k ++ ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf)))
            by simp [encodeFormula, List.append_assoc], hs' false]; exact he)
      | (rw [show unary (m + 1) ++ encodeFormula (UnboundedFormula.any args) ++ suf =
            unary (m + 1) ++ ([true, false, true] ++ (unary k ++ ((List.finRange k).flatMap (fun i => encodeFormula (args i)) ++ suf)))
            by simp [encodeFormula, List.append_assoc], hs' true]; exact he)

theorem skipFormulas_eq {m : Nat} (n : Fin m → Nat) (ps : ∀ i, UnboundedFormula (Fin (n i)))
    (suf : List Bool) :
    skipFormulas m (encodeFields (fun i => encodeFormula (ps i)) ++ suf) = suf := by
  have hwalk : ∀ (k : Nat) (ns : Fin k → Nat) (qs : ∀ i, UnboundedFormula (Fin (ns i))) (b : Nat) (u : List Bool),
      ∃ t ≤ ((List.finRange k).flatMap fun i => encodeFormula (qs i)).length,
        consumeFormulaStep^[t] (unary (b + k) ++ (List.finRange k).flatMap (fun i => encodeFormula (qs i)) ++ u) =
          unary b ++ u := by
    intro k; induction k with
    | zero => intro _ _ _ _; exact ⟨0, Nat.zero_le _, by simp⟩
    | succ k ih =>
      intro ns qs b u
      obtain ⟨t1, ht1, he1⟩ := consume_formula_exact (qs 0) (b + k)
        ((List.finRange k).flatMap (fun i => encodeFormula (qs i.succ)) ++ u)
      obtain ⟨t2, ht2, he2⟩ := ih (fun i => ns i.succ) (fun i => qs i.succ) b u
      refine ⟨t1 + t2, by rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append]; exact Nat.add_le_add ht1 ht2, ?_⟩
      rw [Nat.add_comm t1 t2, Function.iterate_add_apply, List.finRange_succ, List.flatMap_cons,
        List.flatMap_map, show b + (k + 1) = (b + k) + 1 by omega]
      simp only [List.append_assoc] at he1 ⊢
      rw [he1]; simpa [List.append_assoc] using he2
  obtain ⟨t, ht, he⟩ := hwalk m n ps 0 suf
  unfold skipFormulas encodeFields
  have hle : t ≤ ((List.finRange m).flatMap (fun i => encodeFormula (ps i)) ++ suf).length :=
    ht.trans (by simp [List.length_append])
  rw [show ((List.finRange m).flatMap (fun i => encodeFormula (ps i)) ++ suf).length =
      (((List.finRange m).flatMap (fun i => encodeFormula (ps i)) ++ suf).length - t) + t by omega,
    Function.iterate_add_apply]
  have he' : consumeFormulaStep^[t] (unary m ++ ((List.finRange m).flatMap (fun i => encodeFormula (ps i)) ++ suf)) =
      false :: suf := by simpa [List.append_assoc, unary] using he
  rw [he', Function.iterate_fixed (consumeFormulaStep_zero suf)]
  rfl

private theorem consumeFormulaStep_computes : Computes consumeFormulaStep := by
  let s : List Bool → List Bool := id
  have hst := Writes.input s
  have hp := hst.ones
  have hrem := hst.drop (hp.add (Counts.constant s 1))
  have hb0 := hrem.bit (Counts.constant s 0)
  have hb1 := hrem.bit (Counts.constant s 1)
  have hb2 := hrem.bit (Counts.constant s 2)
  have hk := (hrem.drop (Counts.constant s 3)).ones
  have hlit := (hp.sub (Counts.constant s 1)).unary.append (hrem.drop (Counts.constant s 3))
  have hinp := (hp.sub (Counts.constant s 1)).unary.append (hrem.drop ((Counts.constant s 4).add hk))
  have hneg := hp.unary.append (hrem.drop (Counts.constant s 3))
  have hagg := ((hp.sub (Counts.constant s 1)).add hk).unary.append (hrem.drop ((Counts.constant s 4).add hk))
  have inner := Writes.branch (hb0.not.and hb1.not) hlit
    (Writes.branch (hb0.not.and hb1) (Writes.branch hb2.not hinp hneg)
      (Writes.branch (hb0.and hb1.not) hagg hst))
  exact ((Writes.branch (hp.equal (Counts.constant s 0)) hst inner).eq fun w => by
    unfold consumeFormulaStep leadingOnes s
    by_cases h0 : (BitEmit.indexOnes.apply false w).length = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, id_eq]).computes

theorem skipFormulas_writes {A : Type} {s : A → List Bool} {n : A → Nat}
    (C : ∀ a, BooleanCircuit (n a)) {suf : A → List Bool}
    (hcode : Writes s fun a => (encodeFields fun i => encodeFormula ((C a).gate i)) ++ suf a)
    (hgc : Counts s fun a => (C a).gateCount) :
    Writes s suf := by
  -- Use `Writes.iterate` with clipping? Even simpler: `consumeFormulaStep^[t]` on valid formulas shrinks length by ≥ 1 per step!
  let m := fun a => (C a).gateCount
  let code := fun a => (encodeFields fun i => encodeFormula ((C a).gate i)) ++ suf a
  let v (a : A) (t : Nat) : List Bool := consumeFormulaStep^[t] (unary (m a) ++ code a)
  have hbound : ∀ (a : A) (t : Nat), (v a (t + 1)).length ≤ (v a t).length := by
    intro a t
    have hreach : ∀ j : Nat, ∃ p' rs', v a j = unary p' ++ rs' ++ suf a ∧ ValidQueue p' rs' := by
      intro j; induction j with
      | zero =>
        exact ⟨m a, encodeFields fun i => encodeFormula ((C a).gate i),
          by simp [v, code, List.append_assoc],
          validQueue_fields (m a) (fun i => n a + i.val) (fun i => (C a).gate i)⟩
      | succ j ih =>
        obtain ⟨p', rs', he, hv⟩ := ih
        obtain ⟨p'', rs'', hs, hv', _⟩ := consumeFormulaStep_valid (suf a) hv
        exact ⟨p'', rs'', by rw [show v a (j + 1) = consumeFormulaStep (v a j) from Function.iterate_succ_apply' .., he, hs], hv'⟩
    obtain ⟨p', rs', he, hv⟩ := hreach t
    obtain ⟨_, _, hs, _, hle⟩ := consumeFormulaStep_valid (suf a) hv
    rw [show v a (t + 1) = consumeFormulaStep (v a t) from Function.iterate_succ_apply' .., he, hs]
    exact hle
  have hiter := Writes.iterate hcode.length v (hgc.unary.append hcode)
    ((Writes.input (fun z : Rows (fun a => (code a).length) => v z.1 z.2.val)).map consumeFormulaStep_computes
      |>.eq fun z => (Function.iterate_succ_apply' consumeFormulaStep z.2.val _).symm)
    (fun a i _ => hbound a i)
  exact (hiter.drop (Counts.constant s 1)).eq fun a =>
    skipFormulas_eq (fun i => n a + i.val) (fun i => (C a).gate i) (suf a)

private theorem countCond {A : Type} {s : A → List Bool} {p : A → Bool} {m n : A → Nat}
    (hp : Tests s p) (hm : Counts s m) (hn : Counts s n) :
    Counts s fun a => if p a then m a else n a :=
  (Writes.branch hp hm hn).eq fun a => by cases h : p a <;> simp [h]

/-! ### 4. Polynomial-time `BitEmit` compilation of the probe wrappers -/

private theorem encodeSigns_bit_pos {q : Nat} (G : Signs q) (i j : Fin q) (hji : j.val < i.val) :
    (encodeSigns G)[i.val * q + j.val]?.getD false = G.positive i ⟨j.val, hji⟩ := by
  have hlen : (encodeSign G.positive).length = q * q := by simp [encodeSign, encodeTable]
  have hlt : i.val * q + j.val < q * q := by nlinarith [i.isLt, j.isLt]
  rw [encodeSigns, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some]
  simp only [encodeSign, encodeTable, List.getElem_ofFn, finProdFinEquiv, Equiv.coe_fn_symm_mk]
  have hq : 0 < q := by omega
  have hd : (i.val * q + j.val) / q = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hm : (i.val * q + j.val) % q = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hdn : (⟨(i.val * q + j.val) / q, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin q) = i := Fin.ext hd
  have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
      G.positive a u1 = G.positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
  have hc' : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
      G.negative a u1 = G.negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
  simp only [Fin.divNat, Fin.modNat, hd, hm, hji, ↓reduceDIte]
  exact hc _ i hdn _ _ rfl

private theorem encodeSigns_bit_neg {q : Nat} (G : Signs q) (i j : Fin q) (hji : j.val < i.val) :
    (encodeSigns G)[q * q + (i.val * q + j.val)]?.getD false = G.negative i ⟨j.val, hji⟩ := by
  have hlen1 : (encodeSign G.positive).length = q * q := by simp [encodeSign, encodeTable]
  have hlen2 : (encodeSign G.negative).length = q * q := by simp [encodeSign, encodeTable]
  have hlt : i.val * q + j.val < q * q := by nlinarith [i.isLt, j.isLt]
  rw [encodeSigns, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [encodeSign, encodeTable, List.getElem_ofFn, finProdFinEquiv, Equiv.coe_fn_symm_mk]
  have hq : 0 < q := by omega
  have hd : (i.val * q + j.val) / q = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hm : (i.val * q + j.val) % q = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hdn : (⟨(i.val * q + j.val) / q, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin q) = i := Fin.ext hd
  have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
      G.positive a u1 = G.positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
  have hc' : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
      G.negative a u1 = G.negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
  simp only [Fin.divNat, Fin.modNat, hd, hm, hji, ↓reduceDIte]
  first | exact hc _ i hdn _ _ rfl | exact hc' _ i hdn _ _ rfl

private theorem encodeFormula_rename_val {n m : Nat} (p : UnboundedFormula (Fin n))
    (f : Fin n → Fin m) (hf : ∀ i, (f i).val = i.val) :
    encodeFormula (p.renameInputs f) = encodeFormula p := by
  induction p with
  | literal _ => rfl
  | input i => simp [UnboundedFormula.renameInputs, encodeFormula, hf i]
  | neg _ ih => simp [UnboundedFormula.renameInputs, encodeFormula, ih]
  | all _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula]; congr 2; exact funext ih
  | any _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula]; congr 2; exact funext ih

private theorem encode_both {w : Nat} (a b : UnboundedFormula (Fin w)) :
    encodeFormula (UnboundedFormula.both a b) = [true, false, false] ++ unary 2 ++ encodeFormula a ++ encodeFormula b := by
  simp [UnboundedFormula.both, encodeFormula, List.finRange_succ, List.append_assoc]

private theorem encode_either {w : Nat} (a b : UnboundedFormula (Fin w)) :
    encodeFormula (UnboundedFormula.either a b) = [true, false, true] ++ unary 2 ++ encodeFormula a ++ encodeFormula b := by
  simp [UnboundedFormula.either, encodeFormula, List.finRange_succ, List.append_assoc]

theorem encode_modeEqFormula {w h : Nat} (hh : h ≤ w) (val : Nat) :
    encodeFormula (modeEqFormula h hh val) =
      [true, false, false] ++ unary h ++
        (List.finRange h).flatMap fun t =>
          if binaryTranscript h val t then [false, true, false] ++ unary t.val
          else [false, true, true, false, true, false] ++ unary t.val := by
  unfold modeEqFormula encodeFormula
  congr 1; apply List.flatMap_congr; intro t _
  cases hb : binaryTranscript h val t <;> simp [hb, encodeFormula]

theorem encode_probeGatedOutput {q : Nat} (g : BooleanCircuit q) :
    let h := probeWidth q
    encodeCircuit (probeGatedOutput g) =
      unary (g.gateCount + 1) ++ unary (h + q + g.gateCount) ++
        remapFormulaBits (fun k => h + k) (encodeFields fun i => encodeFormula (g.gate i)) ++
        ([true, false, false] ++ unary 2 ++
          encodeFormula (modeEqFormula h (by omega : h ≤ h + q + g.gateCount) 0) ++
          [false, true, false] ++ unary (h + g.output.val)) := by
  dsimp only; unfold probeGatedOutput
  rw [GateBank.encode_pushOutput,
    GateBank.encode_append _ _ (fun k => probeWidth q + k) (fun _ => rfl),
    GateBank.encode_empty, List.nil_append, encode_both]
  have hrm : remapWireNat (probeWidth q + q) q (GateBank.empty (probeWidth q + q)).gateCount
      (fun k => probeWidth q + k) = fun k => probeWidth q + k := by
    funext k; unfold remapWireNat GateBank.empty; dsimp only; split <;> omega
  rw [hrm]
  simp only [GateBank.empty, GateBank.append, Nat.zero_add, encodeFormula, List.append_assoc]
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_))))
  refine congrArg (· ++ _) ?_
  exact (encode_modeEqFormula (w := probeWidth q + q + (0 + g.gateCount)) _ _).trans
    (encode_modeEqFormula (w := probeWidth q + q + g.gateCount) _ _).symm

private theorem two_pow_probeWidth_le (q : Nat) : 2 ^ probeWidth q ≤ 4 * q * q + 2 := by
  unfold probeWidth
  by_cases h : Nat.clog 2 (2 * q * q + 1) ≤ 1
  · rw [Nat.max_eq_left h]; nlinarith
  · rw [Nat.max_eq_right (by omega)]
    set c := Nat.clog 2 (2 * q * q + 1)
    have hlt : 2 ^ (c - 1) < 2 * q * q + 1 := by
      rw [← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
    rw [show c = (c - 1) + 1 by omega, pow_succ']; nlinarith

private theorem modeEq_writes {A : Type} {s : A → List Bool} {h w val : A → Nat}
    (hhw : ∀ a, h a ≤ w a) (hh : Counts s h) (hpow : Counts s fun a => 2 ^ h a) (hval : Counts s val) :
    Writes s fun a => encodeFormula (modeEqFormula (h a) (hhw a) (val a)) := by
  have hbits := Writes.binary hh hpow hval
  have hbit : Tests (rowInput s h) fun z => binaryTranscript (h z.1) (val z.1) z.2 :=
    ((hbits.row h).bit (Counts.column s h)).same fun z => by simp [z.2.isLt]
  have row := Writes.branch hbit
    ((Writes.fixed _ [false, true, false]).append (Counts.column s h).unary)
    ((Writes.fixed _ [false, true, true, false, true, false]).append (Counts.column s h).unary)
  exact (((Writes.fixed s [true, false, false]).append hh.unary).append (Writes.rows hh _ row)).eq fun a =>
    (encode_modeEqFormula (hhw a) (val a)).symm

private theorem probeLocal_writes {A : Type} {s : A → List Bool} {q : A → Nat}
    (G : ∀ a, Signs (q a)) (hq : Counts s q) (hsigns : Writes s fun a => encodeSigns (G a)) :
    Writes (rowInput s fun a => probeWidth (q a) + q a)
      fun z => encodeCircuit (probeNoLastLocal (G z.1) z.2) := by
  let h : A → Nat := fun a => probeWidth (q a)
  have hcap : Counts s fun a => 4 * q a * q a + 2 :=
    (((Counts.constant s 4).mul hq).mul hq).add (Counts.constant s 2)
  have hh : Counts s h := by
    have hc := (((Counts.constant s 2).mul hq).mul hq).add (Counts.constant s 1) |>.clog
    exact (countCond (hc.le (Counts.constant s 1)) (Counts.constant s 1) hc).same fun a => by
      unfold h probeWidth; by_cases h1 : Nat.clog 2 (2 * q a * q a + 1) ≤ 1 <;> simp [h1]; try omega
  have hpow : Counts s fun a => 2 ^ h a := hh.binaryPower hcap fun a => two_pow_probeWidth_le (q a)
  let N := fun a => h a + q a
  let R := Rows N
  let sr := rowInput s N
  have rq := hq.row N; have rh := hh.row N; have rpow := hpow.row N; have rs := hsigns.row N
  have rk := Counts.column s N
  have ri := rk.sub rh
  have hconst : Writes sr fun z => [true, false] ++ unary z.2.val ++ [false, false, true] :=
    ((Writes.fixed sr [true, false]).append rk.unary).append (Writes.fixed sr [false, false, true])
  let termBody (z : R) (j : Fin (z.2.val - h z.1)) : List Bool :=
    let qz := q z.1; let hz := h z.1; let iz := z.2.val - hz
    let posB := (encodeSigns (G z.1))[iz * qz + j.val]?.getD false
    let negB := (encodeSigns (G z.1))[qz * qz + (iz * qz + j.val)]?.getD false
    let pLit := [false, true, false] ++ unary (hz + j.val)
    let pMode := encodeFormula (modeEqFormula hz (by omega : hz ≤ hz + iz) (probeMode qz iz j.val true))
    let nMode := encodeFormula (modeEqFormula hz (by omega : hz ≤ hz + iz) (probeMode qz iz j.val false))
    let pPart := if posB then [true, false, true] ++ unary 2 ++ ([false, true, true] ++ pMode) ++ pLit else [false, false, true]
    let nPart := if negB then [true, false, true] ++ unary 2 ++ ([false, true, true] ++ nMode) ++ ([false, true, true] ++ pLit) else [false, false, true]
    [true, false, false] ++ unary 2 ++ pPart ++ nPart
  have hterm : Writes (rowInput sr fun z => z.2.val - h z.1) fun w => termBody w.1 w.2 := by
    let idx := fun z : R => z.2.val - h z.1
    have wq := rq.row idx; have wh := rh.row idx; have wpow := rpow.row idx
    have wi := ri.row idx; have wj := Counts.column sr idx; have ws := rs.row idx
    have slot := (wi.mul wq).add wj
    have hposB := ws.bit slot
    have hnegB := ws.bit ((wq.mul wq).add slot)
    have hpm : Counts _ (fun w : Rows idx => probeMode (q w.1.1) (w.1.2.val - h w.1.1) w.2.val true) :=
      ((Counts.constant _ 1).add ((Counts.constant _ 2).mul slot)).add (Counts.constant _ 1)
    have hnm : Counts _ (fun w : Rows idx => probeMode (q w.1.1) (w.1.2.val - h w.1.1) w.2.val false) :=
      ((Counts.constant _ 1).add ((Counts.constant _ 2).mul slot)).add (Counts.constant _ 0)
    have hpMode := modeEq_writes (w := fun w : Rows idx => h w.1.1 + (w.1.2.val - h w.1.1)) (fun _ => by omega) wh wpow hpm
    have hnMode := modeEq_writes (w := fun w : Rows idx => h w.1.1 + (w.1.2.val - h w.1.1)) (fun _ => by omega) wh wpow hnm
    have hpLit := (Writes.fixed _ [false, true, false]).append (wh.add wj).unary
    have hlitT := Writes.fixed (rowInput sr idx) [false, false, true]
    have hpPart := Writes.branch hposB
      ((((Writes.fixed _ ([true, false, true] ++ unary 2)).append ((Writes.fixed _ [false, true, true]).append hpMode)).append hpLit)) hlitT
    have hnPart := Writes.branch hnegB
      ((((Writes.fixed _ ([true, false, true] ++ unary 2)).append ((Writes.fixed _ [false, true, true]).append hnMode)).append ((Writes.fixed _ [false, true, true]).append hpLit))) hlitT
    exact (((Writes.fixed _ ([true, false, false] ++ unary 2)).append hpPart).append hnPart).eq fun _ => rfl
  have hcore := (((Writes.fixed sr [true, false]).append rk.unary).append
    (((Writes.fixed sr [true, false, false]).append ri.unary).append (Writes.rows ri termBody hterm)))
  exact (Writes.branch (rk.lt rh) hconst hcore).eq fun z => by
    by_cases hk : z.2.val < probeWidth (q z.1)
    · have hp : probeNoLastLocal (G z.1) z.2 = BooleanCircuit.constant z.2.val true := dite_eq_left hk
      rw [hp]
      simp only [show z.2.val < h z.1 from hk, decide_true, ↓reduceIte,
        encodeCircuit, BooleanCircuit.constant, BooleanCircuit.ofFormula, encodeFields,
        List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, encodeFormula, unary, List.replicate_succ, List.replicate_zero,
        List.cons_append, List.nil_append, List.map_nil, Fin.val_last]
    · have hp : probeNoLastLocal (G z.1) z.2 = BooleanCircuit.ofFormula
          ((probeCoreFormula (G z.1) ⟨z.2.val - probeWidth (q z.1), by have := z.2.isLt; dsimp [N, h] at this; omega⟩).renameInputs
            fun t => ⟨t.val, by have := t.isLt; dsimp at this; omega⟩) := dite_eq_right hk
      rw [hp]
      simp only [show ¬ z.2.val < h z.1 from hk, decide_false, Bool.false_eq_true, ↓reduceIte,
        encodeCircuit, BooleanCircuit.ofFormula, encodeFields, List.finRange_succ, List.finRange_zero,
        List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil, Fin.val_last,
        show unary 1 = [true, false] from rfl]
      rw [encodeFormula_rename_val (n := probeWidth (q z.1) + (z.2.val - probeWidth (q z.1)))
        (m := z.2.val) (probeCoreFormula (G z.1) ⟨z.2.val - probeWidth (q z.1), by have := z.2.isLt; dsimp [N, h] at this; omega⟩)
        (fun t => ⟨t.val, by have := t.isLt; omega⟩) (fun _ => rfl)]
      unfold probeCoreFormula
      simp only [encodeFormula, List.append_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1
      funext j
      have hi : z.2.val - probeWidth (q z.1) < q z.1 := by have := z.2.isLt; simp only [N, h] at this; omega
      have hji : j.val < (⟨z.2.val - probeWidth (q z.1), hi⟩ : Fin (q z.1)).val := j.isLt
      have epos := encodeSigns_bit_pos (G z.1) ⟨z.2.val - probeWidth (q z.1), hi⟩ ⟨j.val, hji.trans hi⟩ hji
      have eneg := encodeSigns_bit_neg (G z.1) ⟨z.2.val - probeWidth (q z.1), hi⟩ ⟨j.val, hji.trans hi⟩ hji
      dsimp only [termBody, h] at epos eneg ⊢
      rw [encode_both, epos, eneg]
      cases (G z.1).positive ⟨z.2.val - probeWidth (q z.1), hi⟩ j <;>
        cases (G z.1).negative ⟨z.2.val - probeWidth (q z.1), hi⟩ j <;>
        simp [encode_either, encodeFormula, List.append_assoc]

private theorem compileProbe_components {A : Type} {s : A → List Bool}
    (I : A → GlobalRankEncoding.Instance)
    (hI : Writes s fun a => GlobalRankEncoding.encodeInstance (I a)) :
    Counts s (fun a => (I a).queries) ∧
    Counts s (fun a => probeWidth (I a).queries) ∧
    Writes s (fun a => encodeSigns (I a).signs) ∧
    Writes s (fun a => encodeCircuit (probeGatedOutput (I a).outputCircuit)) ∧
    Writes s (fun a => encodeNat (I a).threshold) ∧
    Writes (rowInput s fun a => probeWidth (I a).queries + (I a).queries)
      (fun z => encodeCircuit (probeNoLastLocal (I z.1).signs z.2)) := by
  let rest1 (a : A) := encodeSigns (I a).signs ++ (encodeCircuit (I a).outputCircuit ++ encodeNat (I a).threshold)
  obtain ⟨hq, hr1⟩ := Writes.splitUnary (n := fun a => (I a).queries) (w := rest1)
    (hI.eq fun _ => by simp [GlobalRankEncoding.encodeInstance, rest1, List.append_assoc])
  have h2q2 : Counts s fun a => 2 * ((I a).queries * (I a).queries) := (Counts.constant s 2).mul (hq.mul hq)
  have hslen : ∀ a, (encodeSigns (I a).signs).length = 2 * ((I a).queries * (I a).queries) := fun a => by
    simp [encodeSigns, encodeSign, encodeTable]; omega
  have hsigns : Writes s fun a => encodeSigns (I a).signs :=
    (hr1.take h2q2).eq fun a => by simp [rest1, List.take_left' (hslen a)]
  have houtK : Writes s fun a => encodeCircuit (I a).outputCircuit ++ encodeNat (I a).threshold :=
    (hr1.drop h2q2).eq fun a => by simp [rest1, List.drop_left' (hslen a)]
  obtain ⟨hgc, hr2⟩ := Writes.splitUnary (n := fun a => (I a).outputCircuit.gateCount)
    (w := fun a => unary (I a).outputCircuit.output.val ++
      ((encodeFields fun i => encodeFormula ((I a).outputCircuit.gate i)) ++ encodeNat (I a).threshold))
    (houtK.eq fun _ => by simp [encodeCircuit, List.append_assoc])
  obtain ⟨how, hgk⟩ := Writes.splitUnary (n := fun a => (I a).outputCircuit.output.val)
    (w := fun a => (encodeFields fun i => encodeFormula ((I a).outputCircuit.gate i)) ++ encodeNat (I a).threshold) hr2
  have hK : Writes s fun a => encodeNat (I a).threshold := skipFormulas_writes (fun a => (I a).outputCircuit) hgk hgc
  have hgates : Writes s fun a => encodeFields fun i => encodeFormula ((I a).outputCircuit.gate i) :=
    (hgk.take (hgk.length.sub hK.length)).eq fun a => by
      simp
  have hh : Counts s fun a => probeWidth (I a).queries := by
    have hc := (((Counts.constant s 2).mul hq).mul hq).add (Counts.constant s 1) |>.clog
    exact (countCond (hc.le (Counts.constant s 1)) (Counts.constant s 1) hc).same fun a => by
      unfold probeWidth; by_cases h1 : Nat.clog 2 (2 * (I a).queries * (I a).queries + 1) ≤ 1 <;> simp [h1]; omega
  have hpow := hh.binaryPower ((((Counts.constant s 4).mul hq).mul hq).add (Counts.constant s 2))
    fun a => two_pow_probeWidth_le (I a).queries
  have hhL : Counts (indexedWord s) fun v => probeWidth (I v.1).queries := hh.liftIndex
  have hremap := remapFormulaBits_writes (f := fun a k => probeWidth (I a).queries + k) hgates (hhL.add (Counts.index s))
  have hme0 := modeEq_writes (w := fun a => probeWidth (I a).queries + (I a).queries + (I a).outputCircuit.gateCount)
    (fun _ => by omega) hh hpow (Counts.constant s 0)
  have hgateOut : Writes s fun a => encodeCircuit (probeGatedOutput (I a).outputCircuit) :=
    ((((hgc.add (Counts.constant s 1)).unary.append ((hh.add hq).add hgc).unary).append hremap).append
      ((((Writes.fixed s ([true, false, false] ++ unary 2)).append hme0).append (Writes.fixed s [false, true, false])).append
        (hh.add how).unary)).eq fun a => by
      rw [encode_probeGatedOutput]
  exact ⟨hq, hh, hsigns, hgateOut, hK, probeLocal_writes (fun a => (I a).signs) hq hsigns⟩

private theorem probeWitnessSignsNoLast_writes {A : Type} {s : A → List Bool}
    {q : A → Nat} (G : ∀ a, Signs (q a)) (hq : Counts s q) (hsigns : Writes s fun a => encodeSigns (G a)) :
    Writes s fun a => encodeSigns (probeWitnessSignsNoLast (G a)) := by
  let h : A → Nat := fun a => probeWidth (q a)
  have hh : Counts s h := by
    have hc := (((Counts.constant s 2).mul hq).mul hq).add (Counts.constant s 1) |>.clog
    exact (countCond (hc.le (Counts.constant s 1)) (Counts.constant s 1) hc).same fun a => by
      unfold h probeWidth; by_cases h1 : Nat.clog 2 (2 * q a * q a + 1) ≤ 1 <;> simp [h1]; try omega
  let N := fun a => h a + q a
  let N2 := fun a => N a * N a
  have hN := hh.add hq
  have rN := hN.row N2; have rq := hq.row N2; have rh := hh.row N2; have rs := hsigns.row N2
  have col := Counts.column s N2; have ci := col.div rN; have cj := col.mod rN
  have slot := ((ci.sub rh).mul rq).add (cj.sub rh)
  have make : ∀ (isNeg : Bool), Tests (rowInput s N2) (fun z =>
      if hj : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val then
        (if isNeg then (probeWitnessSignsNoLast (G z.1)).negative else (probeWitnessSignsNoLast (G z.1)).positive)
          (finProdFinEquiv.symm z.2).1 ⟨(finProdFinEquiv.symm z.2).2.val, hj⟩
      else false) := fun isNeg => by
    have raw : Tests (rowInput s N2) (fun z =>
        if isNeg then (encodeSigns (G z.1))[q z.1 * q z.1 + ((z.2.val / N z.1 - h z.1) * q z.1 + (z.2.val % N z.1 - h z.1))]?.getD false
        else (encodeSigns (G z.1))[(z.2.val / N z.1 - h z.1) * q z.1 + (z.2.val % N z.1 - h z.1)]?.getD false) := by
      cases isNeg
      · exact rs.bit slot
      · exact rs.bit ((rq.mul rq).add slot)
    exact ((cj.lt ci).cond ((ci.lt rh).cond (Tests.fixed _ false) ((cj.lt rh).cond (Tests.fixed _ true) raw))
      (Tests.fixed _ false)).same fun z => by
      have hpos_N : 0 < N z.1 := by have := probeWidth_pos (q z.1); dsimp [N, h]; omega
      set pt := finProdFinEquiv.symm z.2
      have hfst : pt.1.val = z.2.val / N z.1 := rfl
      have hsnd : pt.2.val = z.2.val % N z.1 := rfl
      have hNeq : h z.1 + q z.1 = N z.1 := rfl
      dsimp only [probeWitnessSignsNoLast]
      by_cases hji : z.2.val % N z.1 < z.2.val / N z.1
      · have hji1 : pt.2.val < pt.1.val := by rwa [hfst, hsnd]
        have hji2 : decide (z.2.val % (h z.1 + q z.1) < z.2.val / (h z.1 + q z.1)) = true := decide_eq_true hji
        simp only [hji1, ↓reduceDIte, hji2]
        by_cases hi : z.2.val / N z.1 < probeWidth (q z.1)
        · have hi1 : pt.1.val < probeWidth (q z.1) := by rwa [hfst]
          have hi2 : decide (z.2.val / (h z.1 + q z.1) < h z.1) = true := decide_eq_true hi
          cases isNeg <;> simp [hi1, hi2]
        · have hi1 : ¬ pt.1.val < probeWidth (q z.1) := by rwa [hfst]
          have hi2 : decide (z.2.val / (h z.1 + q z.1) < h z.1) = false := decide_eq_false hi
          by_cases hj : z.2.val % N z.1 < probeWidth (q z.1)
          · have hj1 : pt.2.val < probeWidth (q z.1) := by rwa [hsnd]
            have hj2 : decide (z.2.val % (h z.1 + q z.1) < h z.1) = true := decide_eq_true hj
            cases isNeg <;> simp [hi1, hi2, hj1, hj2]
          · have hj1 : ¬ pt.2.val < probeWidth (q z.1) := by rwa [hsnd]
            have hj2 : decide (z.2.val % (h z.1 + q z.1) < h z.1) = false := decide_eq_false hj
            have hdivLt : z.2.val / N z.1 < probeWidth (q z.1) + q z.1 := hfst ▸ pt.1.isLt
            have hiq : z.2.val / N z.1 - probeWidth (q z.1) < q z.1 := by omega
            have hjq : z.2.val % N z.1 - probeWidth (q z.1) < z.2.val / N z.1 - probeWidth (q z.1) := by omega
            have e1 : (⟨pt.1.val - probeWidth (q z.1), by omega⟩ : Fin (q z.1)) = ⟨z.2.val / N z.1 - probeWidth (q z.1), hiq⟩ :=
              Fin.ext (show pt.1.val - probeWidth (q z.1) = z.2.val / N z.1 - probeWidth (q z.1) from congrArg (· - probeWidth (q z.1)) hfst)
            have ep : ∀ (a b : Fin (q z.1)) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
                (G z.1).positive a u1 = (G z.1).positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
            have en : ∀ (a b : Fin (q z.1)) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
                (G z.1).negative a u1 = (G z.1).negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
            cases isNeg
            · simp only [Bool.false_eq_true, ↓reduceIte, hi1, hj1, ↓reduceDIte, hi2, hj2]
              exact (encodeSigns_bit_pos (G z.1) ⟨_, hiq⟩ ⟨_, hjq.trans hiq⟩ hjq).trans
                (ep _ _ e1.symm _ _ (congrArg (· - probeWidth (q z.1)) hsnd.symm))
            · simp only [↓reduceIte, hi1, hj1, ↓reduceDIte, hi2, hj2]
              exact (encodeSigns_bit_neg (G z.1) ⟨_, hiq⟩ ⟨_, hjq.trans hiq⟩ hjq).trans
                (en _ _ e1.symm _ _ (congrArg (· - probeWidth (q z.1)) hsnd.symm))
      · have hji1 : ¬ pt.2.val < pt.1.val := by rwa [hfst, hsnd]
        have hji2 : decide (z.2.val % (h z.1 + q z.1) < z.2.val / (h z.1 + q z.1)) = false := decide_eq_false hji
        simp [hji1, hji2]
  exact encodeSigns_writes hN _ (make false) (make true)

theorem compileProbeMinRank_writes {A : Type} {s : A → List Bool}
    (I : A → GlobalRankEncoding.Instance)
    (hI : Writes s fun a => GlobalRankEncoding.encodeInstance (I a)) :
    Writes s fun a => encodeMinRank (compileProbeMinRank (I a)) := by
  obtain ⟨hq, hh, _, hgateOut, hK, hloc⟩ := compileProbe_components I hI
  let N := fun a => probeWidth (I a).queries + (I a).queries
  let M := fun a => N a + 1
  have hN := hh.add hq; have hM := hN.add (Counts.constant s 1)
  have hfw : Writes s fun a => frameWords (List.ofFn fun k => encodeCircuit ((compileProbeMinRank (I a)).localCircuit k)) := by
    have hbody := Writes.rows hN (fun a k => unary (encodeCircuit (probeNoLastLocal (I a).signs k)).length ++
        encodeCircuit (probeNoLastLocal (I a).signs k)) (hloc.length.unary.append hloc)
    exact ((hM.unary.append hbody).append (hgateOut.length.unary.append hgateOut)).eq fun a => by
      simp only [RawSATBatch.frameWords, List.ofFn_eq_map, List.flatMap_map, List.length_map,
        List.length_finRange, compileProbeMinRank, ActualRankEncoding.toMinRank, compileProbeActual]
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      simp [List.append_assoc]
  have hproj : Writes s fun a => encodeCircuit (BooleanCircuit.projection (Fin.last (N a))) :=
    ((Writes.fixed s [false]).append hN.unary).eq fun a => by
      simp only [encodeCircuit, BooleanCircuit.projection, encodeFields, unary, List.finRange_zero,
        List.flatMap_nil, List.append_nil, List.nil_append, List.replicate_zero, Fin.val_last, N]
  exact (hM.unary.append (Writes.pair hfw (Writes.pair hproj hK))).eq fun a => by
    simp [encodeMinRank, compileProbeMinRank, ActualRankEncoding.toMinRank, compileProbeActual, N]

theorem compileProbeNoLastMinRank_writes {A : Type} {s : A → List Bool}
    (I : A → GlobalRankEncoding.Instance)
    (hI : Writes s fun a => GlobalRankEncoding.encodeInstance (I a)) :
    Writes s fun a => encodeMinRank (compileProbeNoLastMinRank (I a)) := by
  obtain ⟨hq, hh, _, hgateOut, hK, hloc⟩ := compileProbe_components I hI
  let N := fun a => probeWidth (I a).queries + (I a).queries
  have hN := hh.add hq
  exact (hN.unary.append (Writes.pair (frameWords_writes hN _ hloc) (Writes.pair hgateOut hK))).eq fun _ => rfl

theorem compileProbeNoLastActual_writes {A : Type} {s : A → List Bool}
    (I : A → GlobalRankEncoding.Instance)
    (hI : Writes s fun a => GlobalRankEncoding.encodeInstance (I a)) :
    Writes s fun a => ActualRankEncoding.encodeInstance (compileProbeNoLastActual (I a)) := by
  obtain ⟨hq, hh, hsigns, hgateOut, hK, hloc⟩ := compileProbe_components I hI
  have hN := hh.add hq
  have hws := probeWitnessSignsNoLast_writes (fun a => (I a).signs) hq hsigns
  exact ((((hN.unary.append hws).append (Writes.rows hN (fun a k => encodeCircuit (probeNoLastLocal (I a).signs k)) hloc)).append hgateOut).append hK).eq fun a => by
    simp [ActualRankEncoding.encodeInstance, compileProbeNoLastActual, encodeFields, List.append_assoc]

theorem compileProbeActual_writes {A : Type} {s : A → List Bool}
    (I : A → GlobalRankEncoding.Instance)
    (hI : Writes s fun a => GlobalRankEncoding.encodeInstance (I a)) :
    Writes s fun a => ActualRankEncoding.encodeInstance (compileProbeActual (I a)) := by
  obtain ⟨hq, hh, hsigns, hgateOut, hK, hloc⟩ := compileProbe_components I hI
  let N := fun a => probeWidth (I a).queries + (I a).queries
  let M := fun a => N a + 1
  let M2 := fun a => M a * M a
  have hN := hh.add hq; have hM := hN.add (Counts.constant s 1)
  have hws0 := probeWitnessSignsNoLast_writes (fun a => (I a).signs) hq hsigns
  have hws : Writes s fun a => encodeSigns (probeWitnessSigns (I a).signs) := by
    have rN := hN.row M2; have rM := hM.row M2; have rs := hws0.row M2
    have col := Counts.column s M2; have ci := col.div rM; have cj := col.mod rM
    have slot := (ci.mul rN).add cj
    have mkS : ∀ (isNeg : Bool), Tests (rowInput s M2) (fun z =>
        if hj : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val then
          (if isNeg then (probeWitnessSigns (I z.1).signs).negative else (probeWitnessSigns (I z.1).signs).positive)
            (finProdFinEquiv.symm z.2).1 ⟨(finProdFinEquiv.symm z.2).2.val, hj⟩
        else false) := fun isNeg => by
      have raw : Tests (rowInput s M2) (fun z =>
          if isNeg then (encodeSigns (probeWitnessSignsNoLast (I z.1).signs))[N z.1 * N z.1 + (z.2.val / M z.1 * N z.1 + z.2.val % M z.1)]?.getD false
          else (encodeSigns (probeWitnessSignsNoLast (I z.1).signs))[z.2.val / M z.1 * N z.1 + z.2.val % M z.1]?.getD false) := by
        cases isNeg
        · exact rs.bit slot
        · exact rs.bit ((rN.mul rN).add slot)
      exact ((cj.lt ci).cond ((ci.lt rN).cond raw (Tests.fixed _ true)) (Tests.fixed _ false)).same fun z => by
        have hpos_M : 0 < M z.1 := Nat.succ_pos _
        set pt := finProdFinEquiv.symm z.2
        have hfst : pt.1.val = z.2.val / M z.1 := rfl
        have hsnd : pt.2.val = z.2.val % M z.1 := rfl
        dsimp only [probeWitnessSigns]
        by_cases hji : z.2.val % M z.1 < z.2.val / M z.1
        · have hji1 : pt.2.val < pt.1.val := by rwa [hfst, hsnd]
          have hji2 : decide (z.2.val % (probeWidth (I z.1).queries + (I z.1).queries + 1) <
              z.2.val / (probeWidth (I z.1).queries + (I z.1).queries + 1)) = true := decide_eq_true hji
          simp only [hji1, ↓reduceDIte, hji2]
          by_cases hi : z.2.val / M z.1 < N z.1
          · have hi1 : pt.1.val < probeWidth (I z.1).queries + (I z.1).queries := by rwa [hfst]
            have hi2 : decide (z.2.val / (probeWidth (I z.1).queries + (I z.1).queries + 1) <
                probeWidth (I z.1).queries + (I z.1).queries) = true := decide_eq_true hi
            have hlt : z.2.val % M z.1 < N z.1 := by omega
            have e1 : (⟨pt.1.val, hi1⟩ : Fin (N z.1)) = ⟨z.2.val / M z.1, hi⟩ := Fin.ext hfst
            let S0 := probeWitnessSignsNoLast (I z.1).signs
            have ep : ∀ (a b : Fin (N z.1)) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
                S0.positive a u1 = S0.positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
            have en : ∀ (a b : Fin (N z.1)) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
                S0.negative a u1 = S0.negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
            cases isNeg
            · simp only [Bool.false_eq_true, ↓reduceIte, hi1, ↓reduceDIte, hi2]
              exact (encodeSigns_bit_pos S0 ⟨_, hi⟩ ⟨_, hlt⟩ hji).trans (ep _ _ e1.symm _ _ hsnd.symm)
            · simp only [↓reduceIte, hi1, ↓reduceDIte, hi2]
              exact (encodeSigns_bit_neg S0 ⟨_, hi⟩ ⟨_, hlt⟩ hji).trans (en _ _ e1.symm _ _ hsnd.symm)
          · have hi1 : ¬ pt.1.val < probeWidth (I z.1).queries + (I z.1).queries := by rwa [hfst]
            have hi2 : decide (z.2.val / (probeWidth (I z.1).queries + (I z.1).queries + 1) <
                probeWidth (I z.1).queries + (I z.1).queries) = false := decide_eq_false hi
            cases isNeg <;> simp [hi1, hi2]
        · have hji1 : ¬ pt.2.val < pt.1.val := by rwa [hfst, hsnd]
          have hji2 : decide (z.2.val % (probeWidth (I z.1).queries + (I z.1).queries + 1) <
              z.2.val / (probeWidth (I z.1).queries + (I z.1).queries + 1)) = false := decide_eq_false hji
          simp [hji1, hji2]
    exact encodeSigns_writes hM _ (mkS false) (mkS true)
  have hproj : Writes s fun a => encodeCircuit (BooleanCircuit.projection (Fin.last (N a))) :=
    ((Writes.fixed s [false]).append hN.unary).eq fun a => by
      simp only [encodeCircuit, BooleanCircuit.projection, encodeFields, unary, List.finRange_zero,
        List.flatMap_nil, List.append_nil, List.nil_append, List.replicate_zero, Fin.val_last, N]
  exact (((((hM.unary.append hws).append (Writes.rows hN (fun a k => encodeCircuit (probeNoLastLocal (I a).signs k)) hloc)).append hgateOut).append hproj).append hK).eq fun a => by
    simp [ActualRankEncoding.encodeInstance, compileProbeActual, encodeFields,
      List.finRange_succ_last, List.flatMap_append, List.flatMap_map, N, List.append_assoc]

theorem compileProbeMinRank_polytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = encodeMinRank (compileProbeMinRank I) :=
  compileProbeMinRank_writes id (Writes.input GlobalRankEncoding.encodeInstance)

theorem compileProbeNoLastMinRank_polytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = encodeMinRank (compileProbeNoLastMinRank I) :=
  compileProbeNoLastMinRank_writes id (Writes.input GlobalRankEncoding.encodeInstance)

theorem compileProbeActual_polytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = ActualRankEncoding.encodeInstance (compileProbeActual I) :=
  compileProbeActual_writes id (Writes.input GlobalRankEncoding.encodeInstance)

theorem compileProbeNoLastActual_polytime :
    ∃ F : Generator, ∀ I : GlobalRankEncoding.Instance,
      F.generate (GlobalRankEncoding.encodeInstance I) = ActualRankEncoding.encodeInstance (compileProbeNoLastActual I) :=
  compileProbeNoLastActual_writes id (Writes.input GlobalRankEncoding.encodeInstance)

theorem compileProbeMinRank_mu_eq_game (G : SuccinctGame) (K M : Nat) (hM : G.OptimalCount M) :
    IsOptimalCertifiedRank (compileProbeMinRank (compileGame G K)).system
      (compileProbeMinRank (compileGame G K)).outputCircuit.eval (2 * M) := by
  rw [compileProbeMinRank_system]
  exact probe_mu_eq_game_rank G M hM

end NPOracle.GameComplexity
