import Theoretical.Semantic.SemanticGraphE2
import Theoretical.Semantic.SemanticGraphE3
import Theoretical.Semantic.SemanticGraphE5
import Theoretical.Semantic.SemanticGraphE6
import Paper.CompressionGap
import Theoretical.Semantic.ConflictSearch
import Theoretical.Machines.BitOracle.BitOraclePrecomposeTrace
import Theoretical.Machines.BitOracle.BitOracleTrace

/-! E7 & §E.7.1–E.7.2:
- Uniform emission and exponential actual-rank compression gap `2^(d+1) - 1` vs `1`
  on the same certificate set (`compressionGapRaw`).
- §E.7.1: `Σ₂ᴾ` counterexample prefix-extension language `CounterexamplePrefix`,
  `∑ 3^i` CEGIS termination bound, `FP^{Σ₂ᴾ}` counterexample self-reduction, and
  `FP^{Π₂ᴾ}` one-pass greedy deletion producing an inclusion-minimal RV graph
  with at most `q * (q - 1)` queries.
- §E.7.2: sound polynomial-time syntactic polarity graph `syntacticGraphBits`,
  `coNP` soundness verification of witness transformers `WitnessTransformerValid`,
  the parity example `V(a, w) = [w = a]`, and the collapse `InNP RelValid → Π₂ᴾ ⊆ NP ∧ NP = coNP`. -/

namespace NPOracle.SemanticGraph

open Turing StateTransition Polynomial
open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution AdaptiveSATBlocks
open TodaExistential.Timed CertificateVerifier

/-! ### 1. E7: Uniform exponential actual-rank compression gap -/

theorem compressionGapRaw_writes {A : Type} {s : A → List Bool} {k : A → Nat}
    (hk : Counts s k) : Writes s (fun a => (compressionGapRaw (k a)).encode) := by
  let q := fun a => k a + 1
  have hq : Counts s q := hk.add (Counts.constant s 1)
  refine rawSystem_encode_writes hq (Counts.constant s 0)
    (fun a i => (compressionGapRaw (k a)).verify i) ?_
  have ci := Counts.column s q
  have isZero := ci.equal (Counts.constant _ 0)
  have hdr := (Writes.fixed _ (unary 1)).append ci.unary
  have c0 := hdr.append (Writes.fixed _ [false, false, false])
  let rCnt := fun z : Rows q => z.2.val - 1
  have hrCnt : Counts (rowInput s q) rCnt := ci.sub (Counts.constant _ 1)
  have notCtrl := Writes.fixed (rowInput s q) ([false, true, true] ++ [false, true, false] ++ unary 0)
  have norItem : Writes (rowInput (rowInput s q) rCnt) (fun u =>
      [false, true, true] ++ ([false, true, false] ++ unary (u.2.val + 1))) :=
    (Writes.fixed _ [false, true, true]).append
      ((Writes.fixed _ [false, true, false]).append ((Counts.column _ rCnt).add (Counts.constant _ 1)).unary)
  have norData := ((Writes.fixed _ [true, false, false]).append hrCnt.unary).append
    (Writes.rows hrCnt (fun z (u : Fin (rCnt z)) =>
      [false, true, true] ++ ([false, true, false] ++ unary (u.val + 1))) norItem)
  have cData := hdr.append ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (notCtrl.append norData))
  refine (Writes.branch isZero c0 cData).eq fun z => ?_
  dsimp only [compressionGapRaw]
  by_cases h0 : z.2.val = 0
  · simp only [h0, decide_true, ↓reduceIte, ↓reduceDIte]
    simp [h0, encodeCircuit, encodeFields, BooleanCircuit.constant,
      BooleanCircuit.ofFormula, encodeFormula, List.append_assoc,
      List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula,
      UnboundedFormula.either, encodeFormula, show List.finRange 2 = [0, 1] from rfl,
      List.append_assoc, List.finRange_succ, List.finRange_zero, List.flatMap_cons,
      List.flatMap_nil, rCnt]

theorem compressionGapRaw_computes :
    ∃ G : Generator, ∀ k : Nat, G.generate (unary k) = (compressionGapRaw k).encode := by
  obtain ⟨G, hG⟩ := compressionGapRaw_writes (Writes.input (id : List Bool → List Bool)).ones
  exact ⟨G, fun k => by
    have h1 : (indexOnes.apply false (unary k)).length = k := by
      have := (readUnary_some_vals (readUnary_encode k [])).1; rwa [List.append_nil] at this
    have hGk : G.generate (unary k) = (compressionGapRaw (indexOnes.apply false (unary k)).length).encode := hG (unary k)
    rwa [h1] at hGk⟩

theorem compressionGapRaw_system (k : Nat) :
    (compressionGapRaw k).system = CompressionGap.uncompressed k := by
  funext i h; apply propext
  have hq : (compressionGapRaw k).q = k + 1 := rfl
  rcases i with ⟨iv, hi⟩
  have hfin (w : Transcript 0) (j : Fin iv) : Fin.append h w ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ = h j := by
    rw [show (⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ : Fin (iv + 0)) = Fin.castAdd 0 j from rfl, Fin.append_left]
  change (∃ w : Transcript 0, ((compressionGapRaw k).verify ⟨iv, hi⟩).eval (Fin.append h w) = true) ↔
    CompressionGap.uncompressed k ⟨iv, hi⟩ h
  dsimp only [compressionGapRaw, CompressionGap.uncompressed]
  by_cases h0 : iv = 0
  · simp [h0, BooleanCircuit.eval_constant]
  · have hpos : 0 < iv := Nat.pos_of_ne_zero h0
    simp only [h0, ↓reduceDIte, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_either,
      UnboundedFormula.eval_neg, UnboundedFormula.eval_input, UnboundedFormula.eval_all,
      Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨w, hc | hnor⟩
      · exact ⟨hpos, Or.inl (by rwa [hfin w ⟨0, hpos⟩] at hc)⟩
      · refine ⟨hpos, Or.inr fun j hj => ?_⟩
        have := hnor ⟨j.val - 1, by omega⟩
        rw [hfin w ⟨j.val - 1 + 1, by omega⟩] at this
        simpa [Nat.sub_add_cancel hj] using this
    · rintro ⟨_, hc | hnor⟩
      · exact ⟨fun z => z.elim0, Or.inl (by rw [hfin _ ⟨0, hpos⟩]; exact hc)⟩
      · refine ⟨fun z => z.elim0, Or.inr fun j => ?_⟩
        rw [hfin _ ⟨j.val + 1, by omega⟩]
        exact hnor ⟨j.val + 1, by omega⟩ (Nat.succ_pos _)

theorem compressionGapRaw_minSigns (k : Nat) :
    minSignGraph (compressionGapRaw k).system = CompressionGap.fullGraph k := by
  rw [compressionGapRaw_system]
  apply subDAG_antisymm
  · exact minSignGraph_le (CompressionGap.full_respects k)
  · refine ⟨fun _ _ h => h.elim, fun i j hn => ?_⟩
    exact CompressionGap.full_graph_le_semantic (minSignGraph (CompressionGap.uncompressed k))
      ((semantic_signs_iff _ _).mpr (minSignGraph_respects _)) i j hn

/-- E7: On the uniformly generated system `compressionGapRaw (d + 1)`, the exact full-history
minimum graph has actual rank `2^(d + 1) - 1`, whereas the empty graph is certificate-preserving
with completion `CompressionGap.reduced (d + 1)`, canonical weight `d + 2`, and actual rank `1`. -/
theorem compressionGapRaw_rank_gap (d : Nat) :
    let F := compressionGapRaw (d + 1)
    minSignGraph F.system = CompressionGap.fullGraph (d + 1) ∧
    IsRank (minSignGraph F.system) (CompressionGap.lastBit d) F.system (2 ^ (d + 1) - 1) ∧
    RelativeValid (CompressionGap.emptyGraph (d + 1)) F.system ∧
    Completion (CompressionGap.emptyGraph (d + 1)) F.system = CompressionGap.reduced (d + 1) ∧
    SameCertificates F.system (Completion (CompressionGap.emptyGraph (d + 1)) F.system) ∧
    IsRank (CompressionGap.emptyGraph (d + 1)) (CompressionGap.lastBit d)
      (Completion (CompressionGap.emptyGraph (d + 1)) F.system) 1 ∧
    canonicalWeight (CompressionGap.emptyGraph (d + 1)) = d + 2 := by
  obtain ⟨hsame, hfull, hred⟩ := CompressionGap.compression_rank_gap d
  have hcomp := CompressionGap.compression_is_completion (d + 1)
  have hrel : RelativeValid (CompressionGap.emptyGraph (d + 1)) (CompressionGap.uncompressed (d + 1)) :=
    (completion_iff _ _).2.mpr ⟨_, CompressionGap.reduced_respects _, hsame⟩
  have hsys : (compressionGapRaw (d + 1)).system = CompressionGap.uncompressed (d + 1) :=
    compressionGapRaw_system (d + 1)
  have hmin : minSignGraph (compressionGapRaw (d + 1)).system = CompressionGap.fullGraph (d + 1) :=
    compressionGapRaw_minSigns (d + 1)
  have hemptyEq : CompressionGap.emptyGraph (d + 1) = (emptySigns (d + 2)).graph := by
    apply subDAG_antisymm <;> exact ⟨fun _ _ h => by simp [CompressionGap.emptyGraph, Signs.graph, emptySigns] at h,
      fun _ _ h => by simp [CompressionGap.emptyGraph, Signs.graph, emptySigns] at h⟩
  refine ⟨hmin, by rw [hmin, hsys]; exact hfull, by rw [hsys]; exact hrel,
    by rw [hsys]; exact hcomp,
    by have hsc : SameCertificates (CompressionGap.uncompressed (d + 1)) (Completion (CompressionGap.emptyGraph (d + 1)) (CompressionGap.uncompressed (d + 1))) := by rw [hcomp]; exact hsame
       exact hsys.symm ▸ hsc,
    by rw [hsys, hcomp]; exact hred, by rw [hemptyEq, emptySigns_canonicalWeight]⟩

/-! ### 2. §E.7.1: `Σ₂ᴾ` counterexample prefix language, CEGIS bound, greedy deletion -/

theorem semanticConflict_card_le {q : Nat} (F : System q) :
    (SemanticConflict.constraints F).card ≤ ∑ i : Fin q, 3 ^ i.val := by
  classical
  let code : (Σ i : Fin q, Fin i.val → Fin 3) → Finset (SemanticConflict.Label q) := fun p =>
    (Finset.univ.filter fun j : Fin p.1.val => p.2 j ≠ 0).image fun j =>
      ⟨p.1, (j, decide (p.2 j = 1))⟩
  have hsub : SemanticConflict.constraints F ⊆ Finset.univ.image code := by
    intro c hc
    simp only [SemanticConflict.constraints, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and] at hc
    obtain ⟨i, x, y, _, _, _, _, rfl⟩ := hc
    rw [Finset.mem_image]
    let f : Fin i.val → Fin 3 := fun j =>
      if history x i j = history y i j then 0
      else if history x i j then 1 else 2
    refine ⟨⟨i, f⟩, Finset.mem_univ _, ?_⟩
    ext lbl
    simp only [code, SemanticConflict.clause, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, ?_⟩
      by_cases he : history x i j = history y i j
      · simp [f, he] at hj
      · simp only [he, ↓reduceIte, Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq,
          Prod.mk.injEq, true_and]
        cases hx : history x i j <;> cases hy : history y i j <;> simp_all [f]
    · rintro ⟨j, hj⟩
      by_cases he : history x i j = history y i j
      · simp [he] at hj
      · simp only [he, ↓reduceIte, Finset.mem_singleton] at hj
        subst lbl
        exact ⟨j, by cases hx : history x i j <;> cases hy : history y i j <;> simp_all [f],
          by cases hx : history x i j <;> cases hy : history y i j <;> simp_all [f]⟩
  calc (SemanticConflict.constraints F).card
      ≤ (Finset.univ.image code).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = ∑ i : Fin q, 3 ^ i.val := by simp [Finset.card_univ, Fintype.card_sigma]

/-- §E.7.1: Counterexample-guided conflict refinement terminates in at most `∑ i, 3^i`
rounds and returns a globally minimum-sign certificate-preserving graph. -/
theorem cegis_termination_bound {q : Nat} (F : System q) :
    ∃ chosen : Finset (SemanticConflict.Label q), ∃ steps : Nat,
      ConflictSearch.Refines (SemanticConflict.constraints F) ∅ chosen steps ∧
      steps ≤ ∑ i : Fin q, 3 ^ i.val ∧
      RelativeValid (SemanticConflict.selectedGraph chosen) F ∧
      ∀ other, RelativeValid (SemanticConflict.selectedGraph other) F → chosen.card ≤ other.card := by
  obtain ⟨chosen, steps, hr, hle, hrv, hmin⟩ := SemanticConflict.minimum_signed_conflict_search F
  exact ⟨chosen, steps, hr, hle.trans (semanticConflict_card_le F), hrv, hmin⟩

theorem counterexamplePrefix_in_sigmaTwo : InSigmaTwo CounterexamplePrefix := by
  let parse (bits : List Bool) : Option (Σ F : RawSystem, Signs F.q × List Bool) :=
    match readUnary bits with
    | none => none
    | some (l, r0) =>
      if l ≤ r0.length then
        match decodeGraphInstance (r0.take l) with
        | none => none
        | some ⟨F, G⟩ =>
          if r0.take l = encodeGraphInstance F G then some ⟨F, (G, r0.drop l)⟩ else none
      else none
  have hparse_iff (bits : List Bool) (F : RawSystem) (G : Signs F.q) (pref : List Bool) :
      parse bits = some ⟨F, (G, pref)⟩ ↔ bits = encodeCounterexamplePrefix F G pref := by
    constructor
    · intro h
      dsimp only [parse] at h
      cases hu : readUnary bits with
      | none => rw [hu] at h; cases h
      | some p0 =>
        obtain ⟨l, r0⟩ := p0; rw [hu] at h
        by_cases hle : l ≤ r0.length
        · simp only [hle, ↓reduceIte] at h
          cases hG : decodeGraphInstance (r0.take l) with
          | none => rw [hG] at h; cases h
          | some inst =>
            obtain ⟨F', G'⟩ := inst; rw [hG] at h
            by_cases hcan : r0.take l = encodeGraphInstance F' G'
            · simp only [hcan, ↓reduceIte, Option.some.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨rfl, hr⟩ := h
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hr)
              have hl : l = (encodeGraphInstance F' G').length := by
                rw [← hcan, List.length_take, min_eq_left hle]
              rw [readUnary_prefix hu, ← List.take_append_drop l r0, hcan, hl]
              simp [encodeCounterexamplePrefix, frame, List.append_assoc]
            · simp only [hcan, ↓reduceIte] at h; cases h
        · simp only [hle, ↓reduceIte] at h; cases h
    · rintro rfl
      simp [parse, encodeCounterexamplePrefix, frame, List.append_assoc,
        readUnary_encode, decodeGraphInstance_encode]
  let px : Polynomial Nat := X + (X + (X + (X * X + (X * X + X))))
  let py : Polynomial Nat := X
  let test (bits : List Bool) (u : Transcript (px.eval bits.length))
      (v : Transcript (py.eval bits.length)) : Bool :=
    match hp : parse bits with
    | none => false
    | some ⟨F, (G, pref)⟩ =>
      have hbe := (hparse_iff bits F G pref).mp hp
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbe, encodeCounterexamplePrefix, encodeGraphInstance, frame, frame]; simp; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [px]
      let n := bits.length
      let iv := (indexOnes.apply false ((List.ofFn u).take n)).length
      if hi : iv < F.q then
        let i : Fin F.q := ⟨iv, hi⟩
        let x : Transcript F.q := fun k => u ⟨n + k.val, by have := k.isLt; omega⟩
        let y : Transcript F.q := fun k => u ⟨2 * n + k.val, by have := k.isLt; omega⟩
        let α : Transcript (F.q * F.witnessBits) := fun k =>
          u ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
        let β : Transcript (F.q * F.witnessBits) := fun k =>
          u ⟨3 * n + n * n + k.val, by
            have := k.isLt; have hqm := Nat.mul_le_mul hq hw; dsimp only [n] at *; omega⟩
        let w1 : Transcript F.witnessBits := fun k =>
          u ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; dsimp only [n] at *; omega⟩
        let w0 : Transcript F.witnessBits := fun k => v ⟨k.val, by have := k.isLt; simp [py]; omega⟩
        decide (pref <+: encodeCounterexample i x y) &&
        decide (∀ j : Fin i.val, history x i j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => history x i ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
        decide (∀ j : Fin i.val, history y i j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => history y i ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
        @decide (LocalLE G.graph i (history x i) (history y i)) (Classical.propDecidable _) &&
        (F.verify i).eval (Fin.append (history x i) w1) &&
        !((F.verify i).eval (Fin.append (history y i) w0))
      else false
  have htest_none : ∀ {bits : List Bool} {u : Transcript (px.eval bits.length)}
      {v : Transcript (py.eval bits.length)}, parse bits = none → test bits u v = false := by
    intro bits u v hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits : List Bool} {u : Transcript (px.eval bits.length)}
      {v : Transcript (py.eval bits.length)} {F : RawSystem} {G : Signs F.q} {pref : List Bool}
      (hp : parse bits = some ⟨F, (G, pref)⟩),
      have hbe := (hparse_iff bits F G pref).mp hp
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbe, encodeCounterexamplePrefix, encodeGraphInstance, frame, frame]; simp; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [px]
      test bits u v =
        let n := bits.length
        let iv := (indexOnes.apply false ((List.ofFn u).take n)).length
        if hi : iv < F.q then
          let i : Fin F.q := ⟨iv, hi⟩
          let x : Transcript F.q := fun k => u ⟨n + k.val, by have := k.isLt; dsimp only [n]; omega⟩
          let y : Transcript F.q := fun k => u ⟨2 * n + k.val, by have := k.isLt; dsimp only [n]; omega⟩
          let α : Transcript (F.q * F.witnessBits) := fun k =>
            u ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp only [n]; omega⟩
          let β : Transcript (F.q * F.witnessBits) := fun k =>
            u ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp only [n]; omega⟩
          let w1 : Transcript F.witnessBits := fun k =>
            u ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; dsimp only [n]; omega⟩
          let w0 : Transcript F.witnessBits := fun k => v ⟨k.val, by have := k.isLt; simp [py]; omega⟩
          decide (pref <+: encodeCounterexample i x y) &&
          decide (∀ j : Fin i.val, history x i j = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => history x i ⟨k.val, k.isLt.trans j.isLt⟩)
                (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
          decide (∀ j : Fin i.val, history y i j = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => history y i ⟨k.val, k.isLt.trans j.isLt⟩)
                (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
          @decide (LocalLE G.graph i (history x i) (history y i)) (Classical.propDecidable _) &&
          (F.verify i).eval (Fin.append (history x i) w1) &&
          !((F.verify i).eval (Fin.append (history y i) w0))
        else false := by
    intro bits u v F G pref hp; dsimp only [test]; split
    · rename_i h'; rw [hp] at h'; cases h'
    · rename_i _ _ _ h'; rw [hp] at h'; cases Option.some.inj h'; rfl
  refine UniformTwo.from_tests py px test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (px.eval bits.length) × Transcript (py.eval bits.length)
    let src := fun a : D => beforeInput (beforeInput a.1 a.2.1) a.2.2
    obtain ⟨hux, hv⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
      (r := fun a => List.ofFn a.2.2) (Writes.input src)
    obtain ⟨hb, hu⟩ := read_frame (w := fun a : D => a.1) (r := fun a => List.ofFn a.2.1) hux
    let l := fun a : D => (indexOnes.apply false a.1).length
    let r0 := fun a : D => a.1.drop (l a + 1)
    let fg := fun a : D => (r0 a).take (l a)
    let fl := fun a : D => (indexOnes.apply false (fg a)).length
    let fBits := fun a : D => ((fg a).drop (fl a + 1)).take (fl a)
    let gBits := fun a : D => ((fg a).drop (fl a + 1)).drop (fl a)
    let q := fun a : D => (indexOnes.apply false (fBits a)).length
    have hu0 := hasUnary_tests hb
    have hl : Counts src l := hb.ones
    have hr0 : Writes src r0 := hb.drop (hl.add (Counts.constant src 1))
    have hfg : Writes src fg := hr0.take hl
    have hfl : Counts src fl := hfg.ones
    have hfBits : Writes src fBits := (hfg.drop (hfl.add (Counts.constant src 1))).take hfl
    have hgBits : Writes src gBits := (hfg.drop (hfl.add (Counts.constant src 1))).drop hfl
    have hq : Counts src q := hfBits.ones
    let canSign (a : D) : List Bool := encodeSigns (ThresholdEncoding.readSigns (q a) (gBits a))
    have hcanW : Writes src canSign := by
      let q2 := fun a => q a * q a
      have col := Counts.column src q2
      have rq := hq.row q2; have rg := hgBits.row q2
      have ci := col.div rq; have cj := col.mod rq
      refine encodeSigns_writes hq _ ?_ ?_
      · refine ((cj.lt ci).and (rg.bit ((rq.mul ci).add cj))).same fun z => ?_
        dsimp only
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / q z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % q z.1 := rfl
        by_cases h : z.2.val % q z.1 < z.2.val / q z.1
        · have h' : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ h
          simp [h, ThresholdEncoding.readSigns, ThresholdEncoding.readSign, ThresholdEncoding.readTable,
            List.getD_eq_getElem?_getD, finProdFinEquiv, Nat.mul_comm]
          try (congr 2; omega)
        · have h' : ¬ (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ h
          simp [h]
      · refine ((cj.lt ci).and ((rg.drop (rq.mul rq)).bit ((rq.mul ci).add cj))).same fun z => ?_
        dsimp only
        have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / q z.1 := rfl
        have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % q z.1 := rfl
        by_cases h : z.2.val % q z.1 < z.2.val / q z.1
        · have h' : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ h
          simp [h, ThresholdEncoding.readSigns, ThresholdEncoding.readSign, ThresholdEncoding.readTable,
            List.getD_eq_getElem?_getD, finProdFinEquiv, Nat.mul_comm]
          try (congr 2; omega)
        · have h' : ¬ (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ h
          simp [h]
    have hvalid : Tests src (fun a => (parse a.1).isSome) := by
      refine (hu0.and ((hl.le hr0.length).and ((isValidGraphInstance_tests hfg).and
        (list_eq_tests hfg (mkFrame hfBits hcanW))))).same fun a => Bool.eq_iff_iff.mpr ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, parse]
      cases h0 : readUnary a.1 with
      | none => simp
      | some p0 =>
        obtain ⟨lv, r0v⟩ := p0; obtain ⟨hlv, hr0v⟩ := readUnary_some_vals h0
        have hfg' : fg a = r0v.take lv := by dsimp [fg, r0, l]; rw [hlv, hr0v]
        simp only [Option.isSome_some, true_and, show l a = lv from hlv,
          show r0 a = r0v by dsimp [r0, l]; rw [hlv, hr0v], hfg']
        split_ifs with hle
        · cases hG : decodeGraphInstance (r0v.take lv) with
          | none => simp [hle]
          | some inst =>
            obtain ⟨F, G⟩ := inst; obtain ⟨gb, hgb, _, hGe⟩ := decodeGraphInstance_spec hG
            have hfb' : fBits a = F.encode := by
              dsimp [fBits, fl]; rw [hfg', hgb, frame, List.append_assoc, first_ones, List.length_replicate,
                List.drop_left' (unary_length _), List.take_left]
            have hgb' : gBits a = gb := by
              dsimp [gBits, fl]; rw [hfg', hgb, frame, List.append_assoc, first_ones, List.length_replicate,
                List.drop_left' (unary_length _), List.drop_left]
            have hq' : q a = F.q := by
              dsimp [q]; rw [hfb', RawSystem.encode, List.append_assoc, first_ones, List.length_replicate]
            have hc' : canSign a = encodeSigns G := by dsimp [canSign]; rw [hq', hgb', ← hGe]
            simp only [hle, true_and, Option.isSome_some, hfb', hc', encodeGraphInstance]
            split_ifs with heq <;> simp [heq]
        · simp [hle]
    let good (a : D) := (parse a.1).isSome = true
    refine Writes.decideCases (p := good) (hvalid.same fun a => by simp [good]) ?_
      ((Writes.fixed _ [false]).eq fun a => by
        have hn : parse a.1.1 = none := Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2)
        simp [htest_none hn])
    let sub : Subtype good → D := Subtype.val
    have hb2 : Writes (fun a => src (sub a)) (fun a => a.1.1) := hb.reindex sub
    have hu2 : Writes (fun a => src (sub a)) (fun a => List.ofFn a.1.2.1) := hu.reindex sub
    have hv2 : Writes (fun a => src (sub a)) (fun a => List.ofFn a.1.2.2) := hv.reindex sub
    let entry (a : Subtype good) := (parse a.1.1).get a.2
    have hbe (a : Subtype good) := (hparse_iff a.1.1 (entry a).1 (entry a).2.1 (entry a).2.2).mp (Option.some_get a.2).symm
    obtain ⟨hfgW, hprefW⟩ := read_frame (w := fun a => encodeGraphInstance (entry a).1 (entry a).2.1)
      (r := fun a => (entry a).2.2) (hb2.eq hbe)
    obtain ⟨hF, hgW⟩ := read_frame (w := fun a => (entry a).1.encode)
      (r := fun a => encodeSigns (entry a).2.1) hfgW
    obtain ⟨hq2, hwb2, _⟩ := rawSystem_params_writes hF
    let iv (a : Subtype good) := (indexOnes.apply false ((List.ofFn a.1.2.1).take a.1.1.length)).length
    have hiv : Counts _ iv := (hu2.take hb2.length).ones
    let inB (a : Subtype good) := iv a < (entry a).1.q
    refine Writes.decideCases (p := inB) ((hiv.lt hq2).same fun a => by simp [inB]) ?_
      ((Writes.fixed _ [false]).eq fun a => by
        dsimp only
        have hget := (Option.some_get a.1.2).symm
        rw [htest_some hget]
        have hni : ¬ iv a.1 < (entry a.1).1.q := a.2
        dsimp only [iv, entry, Option.get] at hni ⊢
        simp only [hni, ↓reduceDIte])
    let sub2 : Subtype inB → Subtype good := Subtype.val
    let src3 (a : Subtype inB) := src (sub (sub2 a))
    have hF3 : Writes src3 (fun a => (entry a.1).1.encode) := hF.reindex sub2
    have hg3 : Writes src3 (fun a => encodeSigns (entry a.1).2.1) := hgW.reindex sub2
    have hpref3 : Writes src3 (fun a => (entry a.1).2.2) := hprefW.reindex sub2
    have hq3 : Counts src3 (fun a => (entry a.1).1.q) := hq2.reindex sub2
    have hwb3 : Counts src3 (fun a => (entry a.1).1.witnessBits) := hwb2.reindex sub2
    have hb3 : Writes src3 (fun a => a.1.1.1) := hb2.reindex sub2
    have hu3 : Writes src3 (fun a => List.ofFn a.1.1.2.1) := hu2.reindex sub2
    have hv3 : Writes src3 (fun a => List.ofFn a.1.1.2.2) := hv2.reindex sub2
    have hiv3 : Counts src3 (fun a => iv a.1) := hiv.reindex sub2
    have hn := hb3.length; have hnn := hn.mul hn
    have hFl (a : Subtype inB) : (entry a.1).1.encode.length ≤ a.1.1.1.length := by
      rw [hbe a.1, encodeCounterexamplePrefix, encodeGraphInstance, frame, frame]; simp; omega
    let iOf (a : Subtype inB) : Fin (entry a.1).1.q := ⟨iv a.1, a.2⟩
    let xOf (a : Subtype inB) : Transcript (entry a.1).1.q := fun k =>
      a.1.1.2.1 ⟨a.1.1.1.length + k.val, by have := (rawSystem_q_le_len _).trans (hFl a); simp [px]; omega⟩
    let yOf (a : Subtype inB) : Transcript (entry a.1).1.q := fun k =>
      a.1.1.2.1 ⟨2 * a.1.1.1.length + k.val, by have := (rawSystem_q_le_len _).trans (hFl a); simp [px]; omega⟩
    let αOf (a : Subtype inB) : Transcript ((entry a.1).1.q * (entry a.1).1.witnessBits) := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + k.val, by
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a))
        simp [px]; omega⟩
    let βOf (a : Subtype inB) : Transcript ((entry a.1).1.q * (entry a.1).1.witnessBits) := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + a.1.1.1.length * a.1.1.1.length + k.val, by
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a))
        simp [px]; omega⟩
    let w1Of (a : Subtype inB) : Transcript (entry a.1).1.witnessBits := fun k =>
      a.1.1.2.1 ⟨3 * a.1.1.1.length + 2 * (a.1.1.1.length * a.1.1.1.length) + k.val, by
        have := (rawSystem_w_le_len _).trans (hFl a); simp [px]; omega⟩
    let w0Of (a : Subtype inB) : Transcript (entry a.1).1.witnessBits := fun k =>
      a.1.1.2.2 ⟨k.val, by have := (rawSystem_w_le_len _).trans (hFl a); simp [py]; omega⟩
    have hxW : Writes src3 (fun a => List.ofFn (xOf a)) := ((hu3.drop hn).take hq3).eq fun a => by
      apply List.ext_getElem <;> simp [xOf, px]; have := (rawSystem_q_le_len _).trans (hFl a); omega
    have hyW : Writes src3 (fun a => List.ofFn (yOf a)) := ((hu3.drop ((Counts.constant _ 2).mul hn)).take hq3).eq fun a => by
      apply List.ext_getElem <;> simp [yOf, px]; have := (rawSystem_q_le_len _).trans (hFl a); omega
    have hhxW : Writes src3 (fun a => List.ofFn (history (xOf a) (iOf a))) := (hxW.take hiv3).eq fun a => by
      apply List.ext_getElem <;> simp [history, iOf, a.2.le]
    have hhyW : Writes src3 (fun a => List.ofFn (history (yOf a) (iOf a))) := (hyW.take hiv3).eq fun a => by
      apply List.ext_getElem <;> simp [history, iOf, a.2.le]
    have hαW : Writes src3 (fun a => List.ofFn (αOf a)) := ((hu3.drop ((Counts.constant _ 3).mul hn)).take (hq3.mul hwb3)).eq fun a => by
      apply List.ext_getElem <;> simp [αOf, px]
      have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a)); omega
    have hβW : Writes src3 (fun a => List.ofFn (βOf a)) :=
      ((hu3.drop (((Counts.constant _ 3).mul hn).add hnn)).take (hq3.mul hwb3)).eq fun a => by
        apply List.ext_getElem <;> simp [βOf, px]
        have := Nat.mul_le_mul ((rawSystem_q_le_len _).trans (hFl a)) ((rawSystem_w_le_len _).trans (hFl a)); omega
    have hw1W : Writes src3 (fun a => List.ofFn (w1Of a)) :=
      ((hu3.drop (((Counts.constant _ 3).mul hn).add ((Counts.constant _ 2).mul hnn))).take hwb3).eq fun a => by
        apply List.ext_getElem <;> simp [w1Of, px]; have := (rawSystem_w_le_len _).trans (hFl a); omega
    have hw0W : Writes src3 (fun a => List.ofFn (w0Of a)) := (hv3.take hwb3).eq fun a => by
      apply List.ext_getElem <;> simp [w0Of, py]; have := (rawSystem_w_le_len _).trans (hFl a); omega
    have hiBits : Writes _ (fun a : Subtype inB => List.ofFn (fun k : Fin (entry a.1).1.q => decide (k.val < (iOf a).val))) :=
      Writes.digits hq3 _ ((Counts.column _ (fun a : Subtype inB => (entry a.1).1.q)).lt
        (hiv3.row (fun a : Subtype inB => (entry a.1).1.q)))
    have hceW : Writes _ (fun a => encodeCounterexample (iOf a) (xOf a) (yOf a)) :=
      (hiBits.append hxW).append hyW
    have hpT := isPrefix_tests hpref3 hceW
    have hc1 := prefixCertified_checks hF3 iOf hiv3 _ hhxW αOf hαW
    have hc2 := prefixCertified_checks hF3 iOf hiv3 _ hhyW βOf hβW
    have hle := localLE_checks hq3 hg3 iOf hiv3 _ _ hhxW hhyW
    have ev1 := evalRawVerify_tests hF3 iOf hiv3 _ hhxW w1Of hw1W
    have ev0 := evalRawVerify_tests hF3 iOf hiv3 _ hhyW w0Of hw0W
    refine (((((hpT.isTrue.and hc1).and hc2).and hle).and ev1.isTrue).and ev0.not.isTrue).same fun a => Bool.eq_iff_iff.mpr ?_
    have hget := (Option.some_get a.1.2).symm
    dsimp only; rw [htest_some hget]
    have hi' : (indexOnes.apply false ((List.ofFn a.1.1.2.1).take a.1.1.1.length)).length < (entry a.1).1.q := a.2
    dsimp only [entry, Option.get] at hi' ⊢
    simp only [hi', ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    simp only [iOf, iv, xOf, yOf, αOf, βOf, w1Of, w0Of, entry, Option.get]
  · intro bits
    cases hp : parse bits with
    | none =>
      simp only [CounterexamplePrefix, htest_none hp, Bool.false_eq_true, forall_const, exists_const, iff_false]
      rintro ⟨F, G, pref, hbe, _⟩
      rw [(hparse_iff bits F G pref).mpr hbe] at hp; cases hp
    | some inst =>
      obtain ⟨F, G, pref⟩ := inst
      have hbe := (hparse_iff bits F G pref).mp hp
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbe, encodeCounterexamplePrefix, encodeGraphInstance, frame, frame]; simp; omega
      have hq : F.q ≤ bits.length := (rawSystem_q_le_len F).trans hFl
      have hw : F.witnessBits ≤ bits.length := (rawSystem_w_le_len F).trans hFl
      have hpx : px.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [px]
      have htest_at (u : Transcript (px.eval bits.length)) (v : Transcript (py.eval bits.length)) :
          test bits u v =
            (let n := bits.length
             let iv := (indexOnes.apply false ((List.ofFn u).take n)).length
             if hi : iv < F.q then
               let i : Fin F.q := ⟨iv, hi⟩
               let x : Transcript F.q := fun k => u ⟨n + k.val, by have := k.isLt; dsimp only [n]; omega⟩
               let y : Transcript F.q := fun k => u ⟨2 * n + k.val, by have := k.isLt; dsimp only [n]; omega⟩
               let α : Transcript (F.q * F.witnessBits) := fun k =>
                 u ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp only [n]; omega⟩
               let β : Transcript (F.q * F.witnessBits) := fun k =>
                 u ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; dsimp only [n]; omega⟩
               let w1 : Transcript F.witnessBits := fun k =>
                 u ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; dsimp only [n]; omega⟩
               let w0 : Transcript F.witnessBits := fun k => v ⟨k.val, by have := k.isLt; simp [py]; omega⟩
               decide (pref <+: encodeCounterexample i x y) &&
               decide (∀ j : Fin i.val, history x i j = true →
                 (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
                   (Fin.append (fun k : Fin j.val => history x i ⟨k.val, k.isLt.trans j.isLt⟩)
                     (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
               decide (∀ j : Fin i.val, history y i j = true →
                 (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
                   (Fin.append (fun k : Fin j.val => history y i ⟨k.val, k.isLt.trans j.isLt⟩)
                     (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
               @decide (LocalLE G.graph i (history x i) (history y i)) (Classical.propDecidable _) &&
               (F.verify i).eval (Fin.append (history x i) w1) &&
               !((F.verify i).eval (Fin.append (history y i) w0))
             else false) := by
        dsimp only [test]; split
        · rename_i h'; rw [hp] at h'; cases h'
        · rename_i F'' G'' pref'' h'; rw [hp] at h'; cases Option.some.inj h'; rfl
      constructor
      · rintro ⟨F', G', pref', hbe', i, x, y, ⟨hx, hy, hle, ⟨w1, hw1⟩, hno⟩, hpr⟩
        have hpe := (hparse_iff bits F' G' pref').mpr hbe'
        rw [hp, Option.some.injEq, Sigma.mk.inj_iff] at hpe
        obtain ⟨rfl, hr⟩ := hpe; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hr)
        let F' := F
        obtain ⟨α, hα⟩ := (certifiedBefore_witness_iff F' i (history x i)).mp ⟨x, hx, rfl⟩
        obtain ⟨β, hβ⟩ := (certifiedBefore_witness_iff F' i (history y i)).mp ⟨y, hy, rfl⟩
        let n := bits.length
        let u : Transcript (px.eval n) := fun s =>
          if hs0 : s.val < i.val then true
          else if hs1 : n ≤ s.val ∧ s.val - n < F'.q then x ⟨s.val - n, hs1.2⟩
          else if hs2 : 2 * n ≤ s.val ∧ s.val - 2 * n < F'.q then y ⟨s.val - 2 * n, hs2.2⟩
          else if hs3 : 3 * n ≤ s.val ∧ s.val - 3 * n < F'.q * F'.witnessBits then α ⟨s.val - 3 * n, hs3.2⟩
          else if hs4 : 3 * n + n * n ≤ s.val ∧ s.val - (3 * n + n * n) < F'.q * F'.witnessBits then
            β ⟨s.val - (3 * n + n * n), hs4.2⟩
          else if hs5 : 3 * n + 2 * (n * n) ≤ s.val ∧ s.val - (3 * n + 2 * (n * n)) < F'.witnessBits then
            w1 ⟨s.val - (3 * n + 2 * (n * n)), hs5.2⟩
          else false
        have hones : (indexOnes.apply false ((List.ofFn u).take n)).length = i.val := by
          have ht : (List.ofFn u).take n = unary i.val ++ List.replicate (n - i.val - 1) false := by
            have hi' : i.val < F.q := i.isLt
            apply List.ext_getElem
            · simp [hpx, unary_length, n]; omega
            · intro s hs1 _; have hslt : s < n := by simp [hpx, n] at hs1; omega
              have hslen : s < (unary i.val ++ List.replicate (n - i.val - 1) false).length := by
                simp only [List.length_append, unary_length, List.length_replicate, n]; omega
              have huEq : (unary i.val ++ List.replicate (n - i.val - 1) false)[s]'hslen =
                  (List.replicate i.val true ++ (false :: List.replicate (n - i.val - 1) false))[s]'(by
                    simp only [List.length_append, List.length_replicate, List.length_cons, n]; omega) := by
                simp only [unary, List.append_assoc, List.singleton_append]
              rw [List.getElem_take, List.getElem_ofFn, huEq]
              by_cases hsi : s < i.val
              · simp [u, hsi, List.getElem_append_left]
              · rw [List.getElem_append_right (by simp; omega)]
                have huF : u ⟨s, by dsimp only [n] at *; omega⟩ = false := by
                  dsimp only [u, n, F']
                  rw [dite_eq_right hsi, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
                    dite_eq_right (by omega), dite_eq_right (by omega)]
                rw [huF]
                by_cases he : s = i.val
                · simp [he]
                · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show s - i.val ≠ 0 by omega)
                  simp only [List.length_replicate, hd, List.getElem_cons_succ, List.getElem_replicate]
          rw [ht]
          exact (readUnary_some_vals (readUnary_encode i.val (List.replicate (n - i.val - 1) false))).1
        refine ⟨u, fun v => ?_⟩
        rw [htest_at u v]
        dsimp only
        have hones' : (indexOnes.apply false (List.take bits.length (List.ofFn u))).length = i.val := hones
        generalize (indexOnes.apply false (List.take bits.length (List.ofFn u))).length = iv0 at hones' ⊢
        subst hones'
        simp only [i.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Fin.eta]
        have hqm : F.q * F.witnessBits ≤ bits.length * bits.length := Nat.mul_le_mul hq hw
        have hi' : i.val < F.q := i.isLt
        have hpxn : px.eval n = bits.length + (bits.length + (bits.length +
            (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := hpx
        have hxE : (fun k : Fin F.q => u ⟨bits.length + k.val, by have := k.isLt; omega⟩) = x := funext fun k => by
          have := k.isLt; dsimp only [u, n, F']
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg x (Fin.ext (by simp only; omega))
        have hyE : (fun k : Fin F.q => u ⟨2 * bits.length + k.val, by have := k.isLt; omega⟩) = y := funext fun k => by
          have := k.isLt; dsimp only [u, n, F']
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg y (Fin.ext (by simp only; omega))
        have hαE : (fun k : Fin (F.q * F.witnessBits) => u ⟨3 * bits.length + k.val, by have := k.isLt; omega⟩) = α := funext fun k => by
          have := k.isLt; dsimp only [u, n, F']
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg α (Fin.ext (by simp only; omega))
        have hβE : (fun k : Fin (F.q * F.witnessBits) => u ⟨3 * bits.length + bits.length * bits.length + k.val, by have := k.isLt; omega⟩) = β := funext fun k => by
          have := k.isLt; dsimp only [u, n, F']
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg β (Fin.ext (by simp only; omega))
        have hw1E : (fun k : Fin F.witnessBits => u ⟨3 * bits.length + 2 * (bits.length * bits.length) + k.val, by have := k.isLt; omega⟩) = w1 := funext fun k => by
          have := k.isLt; dsimp only [u, n, F']
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          exact congrArg w1 (Fin.ext (by simp only; omega))
        refine ⟨⟨⟨⟨⟨by simpa only [hxE, hyE] using hpr, by simpa only [hxE, hαE] using hα⟩,
          by simpa only [hyE, hβE] using hβ⟩, by simpa only [hxE, hyE] using hle⟩,
          by simpa only [hxE, hw1E] using hw1⟩, ?_⟩
        apply Bool.eq_false_iff.mpr; intro hv
        exact hno ⟨fun k => v ⟨k.val, by simp [py]; omega⟩, by simpa only [hyE] using hv⟩
      · rintro ⟨u, hu⟩
        have h0 := hu (fun _ => false)
        rw [htest_at u (fun _ => false)] at h0
        dsimp only at h0
        by_cases hi : (indexOnes.apply false ((List.ofFn u).take bits.length)).length < F.q
        · simp only [hi, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h0
          let i : Fin F.q := ⟨(indexOnes.apply false ((List.ofFn u).take bits.length)).length, hi⟩
          let x : Transcript F.q := fun k => u ⟨bits.length + k.val, by have := k.isLt; omega⟩
          let y : Transcript F.q := fun k => u ⟨2 * bits.length + k.val, by have := k.isLt; omega⟩
          obtain ⟨xt, hxt, hxE⟩ := (certifiedBefore_witness_iff F i (history x i)).mpr ⟨_, h0.1.1.1.1.2⟩
          obtain ⟨yt, hyt, hyE⟩ := (certifiedBefore_witness_iff F i (history y i)).mpr ⟨_, h0.1.1.1.2⟩
          have hxC : CertifiedBefore F.system x i.val := fun j hj hxj => by
            have h1 : xt j = true := by have := congrFun hxE ⟨j.val, hj⟩; simp [history] at this; rwa [this]
            have h2 : history xt j = history x j := funext fun k => congrFun hxE ⟨k.val, k.isLt.trans hj⟩
            rw [← h2]; exact hxt j hj h1
          have hyC : CertifiedBefore F.system y i.val := fun j hj hyj => by
            have h1 : yt j = true := by have := congrFun hyE ⟨j.val, hj⟩; simp [history] at this; rwa [this]
            have h2 : history yt j = history y j := funext fun k => congrFun hyE ⟨k.val, k.isLt.trans hj⟩
            rw [← h2]; exact hyt j hj h1
          refine ⟨F, G, pref, hbe, i, x, y, ⟨hxC, hyC, h0.1.1.2, ⟨_, h0.1.2⟩, ?_⟩, h0.1.1.1.1.1⟩
          rintro ⟨w0, hw0⟩
          let v0 : Transcript (py.eval bits.length) := fun s => if hs : s.val < F.witnessBits then w0 ⟨s.val, hs⟩ else false
          have hv : test bits u v0 = true := hu v0
          rw [htest_at u v0] at hv
          dsimp only at hv
          simp only [hi, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hv
          have : (F.verify i).eval (Fin.append (history y i) w0) = false := by
            convert hv.2 using 2; congr 1; funext k; simp [v0, k.isLt]
          rw [hw0] at this; cases this
        · simp only [hi, ↓reduceDIte, Bool.false_eq_true] at h0

theorem searchCounterexampleAux_len (F : RawSystem) (G : Signs F.q) (s : Nat) :
    (searchCounterexampleAux F G s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [searchCounterexampleAux, ih]

theorem searchCounterexampleAux_spec (F : RawSystem) (G : Signs F.q)
    (hbad : ¬ RelativeValid G.graph F.system) :
    ∃ (i : Fin F.q) (x y : Transcript F.q),
      IsRVCounterexample F.system G.graph i x y ∧
      searchCounterexampleAux F G (3 * F.q) = encodeCounterexample i x y := by
  have hpref : ∀ s : Nat, s ≤ 3 * F.q → ∃ (i : Fin F.q) (x y : Transcript F.q),
      IsRVCounterexample F.system G.graph i x y ∧
      searchCounterexampleAux F G s <+: encodeCounterexample i x y := by
    intro s; induction s with
    | zero =>
      intro _
      unfold RelativeValid at hbad; push Not at hbad
      obtain ⟨i, x, y, hx, hy, hle, h1, h0⟩ := hbad
      exact ⟨i, x, y, ⟨hx, hy, hle, h1, h0⟩, List.nil_prefix⟩
    | succ s ih =>
      intro hs
      obtain ⟨i, x, y, hce, hp⟩ := ih (by omega)
      unfold searchCounterexampleAux
      classical
      by_cases h1 : CounterexamplePrefix (encodeCounterexamplePrefix F G (searchCounterexampleAux F G s ++ [true]))
      · simp only [h1, decide_true]
        obtain ⟨F', G', pref', hbe, i', x', y', hce', hp'⟩ := h1
        have he1 := frame_eq_iff hbe
        have he2 := decodeGraphInstance_encode F G
        rw [he1.1, decodeGraphInstance_encode] at he2
        simp only [Option.some.injEq, Sigma.mk.inj_iff] at he2
        obtain ⟨rfl, hGe⟩ := he2; obtain rfl := eq_of_heq hGe
        exact ⟨i', x', y', hce', he1.2 ▸ hp'⟩
      · simp only [h1, decide_false]
        obtain ⟨tail, htail⟩ := hp
        cases tail with
        | nil =>
          have hlen : (encodeCounterexample i x y).length = 3 * F.q := by simp [encodeCounterexample]; omega
          have := congrArg List.length htail; simp [searchCounterexampleAux_len, hlen] at this; omega
        | cons b rest =>
          cases b with
          | true =>
            exfalso; apply h1
            exact ⟨F, G, _, rfl, i, x, y, hce, ⟨rest, by simpa [List.append_assoc] using htail⟩⟩
          | false =>
            exact ⟨i, x, y, hce, ⟨rest, by simpa [List.append_assoc] using htail⟩⟩
  obtain ⟨i, x, y, hce, hp⟩ := hpref (3 * F.q) le_rfl
  obtain ⟨tail, htail⟩ := hp
  have hlen : (encodeCounterexample i x y).length = 3 * F.q := by simp [encodeCounterexample]; omega
  have ht0 : tail = [] := by
    have := congrArg List.length htail
    rw [List.length_append, searchCounterexampleAux_len, hlen] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  exact ⟨i, x, y, hce, by simpa [ht0] using htail⟩

theorem relativeValid_mono {q : Nat} {G H : SignedDAG q} (h : SubDAG G H)
    {F : System q} (hG : RelativeValid G F) : RelativeValid H F :=
  fun i x y hx hy hle => hG i x y hx hy (localLE_anti h hle)

private theorem eraseSign_sub {q : Nat} (G : Signs q) (i : Fin q) (j : Fin i.val) (b : Bool) :
    SubDAG (eraseSign G i j b).graph G.graph := by
  constructor <;> intro a c h <;> simp [Signs.graph, eraseSign] at h ⊢ <;> exact h.1

private theorem eraseSign_mono {q : Nat} {G H : Signs q} (h : SubDAG G.graph H.graph)
    (i : Fin q) (j : Fin i.val) (b : Bool) :
    SubDAG (eraseSign G i j b).graph (eraseSign H i j b).graph := by
  constructor
  · intro a c hp; simp only [Signs.graph, eraseSign, Bool.and_eq_true] at hp ⊢
    exact ⟨h.1 a c hp.1, hp.2⟩
  · intro a c hn; simp only [Signs.graph, eraseSign, Bool.and_eq_true] at hn ⊢
    exact ⟨h.2 a c hn.1, hn.2⟩

/-- §E.7.1: One-pass greedy deletion from the complete graph outputs an inclusion-minimal
certificate-preserving graph. -/
theorem greedyDelete_minimal (F : RawSystem) :
    RelativeValid (greedyDelete F).graph F.system ∧
    ∀ G' : Signs F.q, StrictSubDAG G'.graph (greedyDelete F).graph → ¬ RelativeValid G'.graph F.system := by
  have hloop : ∀ (lbls : List (Σ i : Fin F.q, Fin i.val × Bool)) (G : Signs F.q),
      RelativeValid G.graph F.system →
      let R := greedyDeleteLoop F lbls G
      RelativeValid R.graph F.system ∧ SubDAG R.graph G.graph ∧
      ∀ lbl ∈ lbls,
        (if lbl.2.2 then R.positive lbl.1 lbl.2.1 = true else R.negative lbl.1 lbl.2.1 = true) →
        ¬ RelativeValid (eraseSign R lbl.1 lbl.2.1 lbl.2.2).graph F.system := by
    intro lbls; induction lbls with
    | nil => intro G hG; exact ⟨hG, ⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ h => (List.not_mem_nil h).elim⟩
    | cons lbl rest ih =>
      intro G hG
      unfold greedyDeleteLoop
      classical
      by_cases hcand : RelativeValid (eraseSign G lbl.1 lbl.2.1 lbl.2.2).graph F.system
      · simp only [hcand, ↓reduceIte]
        obtain ⟨hr, hsub, hmin⟩ := ih (eraseSign G lbl.1 lbl.2.1 lbl.2.2) hcand
        refine ⟨hr, ⟨fun a b h => (eraseSign_sub G _ _ _).1 a b (hsub.1 a b h),
          fun a b h => (eraseSign_sub G _ _ _).2 a b (hsub.2 a b h)⟩, fun l hl hp => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · rcases l with ⟨li, lj, lb⟩
          cases lb with
          | true =>
            simp only [↓reduceIte] at hp
            have := hsub.1 li lj hp; simp [Signs.graph, eraseSign] at this
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hp
            have := hsub.2 li lj hp; simp [Signs.graph, eraseSign] at this
        · exact hmin l hl hp
      · simp only [hcand, ↓reduceIte]
        obtain ⟨hr, hsub, hmin⟩ := ih G hG
        refine ⟨hr, hsub, fun l hl hp => ?_⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · intro her; exact hcand (relativeValid_mono (eraseSign_mono hsub _ _ _) her)
        · exact hmin l hl hp
  have hfull : RelativeValid (fullSigns F.q).graph F.system := by
    intro i x y _ _ hle hx
    have : history x i = history y i := funext fun j =>
      Bool.eq_iff_iff.mpr ⟨(hle j).1 (by simp [Signs.graph, fullSigns]),
        (hle j).2 (by simp [Signs.graph, fullSigns])⟩
    rwa [← this]
  obtain ⟨hr, _, hmin⟩ := hloop (allSignLabels F.q) (fullSigns F.q) hfull
  refine ⟨hr, fun G' ⟨hsub, hns⟩ hrv' => ?_⟩
  have hex : ∃ lbl : Σ i : Fin F.q, Fin i.val × Bool,
      (if lbl.2.2 then (greedyDelete F).positive lbl.1 lbl.2.1 = true ∧ G'.positive lbl.1 lbl.2.1 = false
       else (greedyDelete F).negative lbl.1 lbl.2.1 = true ∧ G'.negative lbl.1 lbl.2.1 = false) := by
    by_contra hall; push Not at hall; apply hns
    constructor
    · intro i j hp
      have := hall ⟨i, (j, true)⟩; simp only [↓reduceIte, not_and, Bool.not_eq_false] at this
      exact this hp
    · intro i j hn
      have := hall ⟨i, (j, false)⟩; simp only [Bool.false_eq_true, ↓reduceIte, not_and, Bool.not_eq_false] at this
      exact this hn
  obtain ⟨lbl, hlbl⟩ := hex
  have hmem : lbl ∈ allSignLabels F.q := by
    simp only [allSignLabels, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
    cases hb : lbl.2.2
    · exact ⟨lbl.1, lbl.2.1, Or.inr (Sigma.ext rfl (heq_of_eq (Prod.ext rfl hb)))⟩
    · exact ⟨lbl.1, lbl.2.1, Or.inl (Sigma.ext rfl (heq_of_eq (Prod.ext rfl hb)))⟩
  have hsubE : SubDAG G'.graph (eraseSign (greedyDelete F) lbl.1 lbl.2.1 lbl.2.2).graph := by
    constructor
    · intro a b hp; simp only [Signs.graph, eraseSign, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨hsub.1 a b hp, ?_⟩
      cases hb : lbl.2.2
      · left; rfl
      · right; rintro ⟨ha, hbv⟩
        have hae : a = lbl.1 := Fin.ext ha; subst hae
        have hbe : b = lbl.2.1 := Fin.ext hbv; subst hbe
        simp only [hb, ↓reduceIte] at hlbl
        exact Bool.noConfusion (hlbl.2.symm.trans hp)
    · intro a b hn; simp only [Signs.graph, eraseSign, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not]
      refine ⟨hsub.2 a b hn, ?_⟩
      cases hb : lbl.2.2
      · right; rintro ⟨ha, hbv⟩
        have hae : a = lbl.1 := Fin.ext ha; subst hae
        have hbe : b = lbl.2.1 := Fin.ext hbv; subst hbe
        simp only [hb] at hlbl
        exact Bool.noConfusion (hlbl.2.symm.trans hn)
      · left; rfl
  exact hmin lbl hmem (by cases hb : lbl.2.2 <;> simp only [hb, ↓reduceIte] at hlbl ⊢ <;> exact hlbl.1)
    (relativeValid_mono hsubE hrv')

/-! ### 3. `OracleFold`: polynomial-time adaptive `n`-round traced oracle loop -/

namespace OracleFold

def seq (step : List Bool → List Bool) (O : List Bool → Bool) (w : List Bool) : Nat → List Bool
  | 0 => []
  | r + 1 => let acc := seq step O w r; acc ++ [O (step (frame w acc))]

def queries (step : List Bool → List Bool) (O : List Bool → Bool) (w : List Bool) : Nat → List (List Bool)
  | 0 => []
  | r + 1 => queries step O w r ++ [step (frame w (seq step O w r))]

theorem queries_length (step : List Bool → List Bool) (O : List Bool → Bool) (w : List Bool) (n : Nat) :
    (queries step O w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [queries, ih]

theorem seq_length (step : List Bool → List Bool) (O : List Bool → Bool) (w : List Bool) (n : Nat) :
    (seq step O w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seq, ih]

variable (step : Generator)

inductive Stack where
  | sub (k : step.machine.K)
  | cnt | inp | accRev | tmp | len | out

instance : DecidableEq (Stack step) :=
  letI := step.machine.kDecidableEq
  fun x y => match x, y with
    | .sub a, .sub b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
    | .cnt, .cnt | .inp, .inp | .accRev, .accRev | .tmp, .tmp | .len, .len | .out, .out => isTrue rfl
    | .sub _, .cnt | .sub _, .inp | .sub _, .accRev | .sub _, .tmp | .sub _, .len | .sub _, .out
    | .cnt, .sub _ | .cnt, .inp | .cnt, .accRev | .cnt, .tmp | .cnt, .len | .cnt, .out
    | .inp, .sub _ | .inp, .cnt | .inp, .accRev | .inp, .tmp | .inp, .len | .inp, .out
    | .accRev, .sub _ | .accRev, .cnt | .accRev, .inp | .accRev, .tmp | .accRev, .len | .accRev, .out
    | .tmp, .sub _ | .tmp, .cnt | .tmp, .inp | .tmp, .accRev | .tmp, .len | .tmp, .out
    | .len, .sub _ | .len, .cnt | .len, .inp | .len, .accRev | .len, .tmp | .len, .out
    | .out, .sub _ | .out, .cnt | .out, .inp | .out, .accRev | .out, .tmp | .out, .len =>
        isFalse (by intro e; cases e)

instance : Fintype (Stack step) :=
  letI := step.machine.kFin
  Fintype.ofEquiv (step.machine.K ⊕ Fin 6)
    { toFun := fun | .inl k => .sub k | .inr 0 => .cnt | .inr 1 => .inp | .inr 2 => .accRev
                   | .inr 3 => .tmp | .inr 4 => .len | .inr 5 => .out
      invFun := fun | .sub k => .inl k | .cnt => .inr 0 | .inp => .inr 1 | .accRev => .inr 2
                    | .tmp => .inr 3 | .len => .inr 4 | .out => .inr 5
      left_inv := fun
        | .inl _ => rfl
        | .inr i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

def Alphabet : Stack step → Type
  | .sub k => step.machine.Γ k
  | _ => Bool

inductive Ctrl where
  | readCnt | next | prepAcc | restoreAcc | revBase | emitBase | emitLen | ask | drain | finish
  deriving DecidableEq

instance : Fintype Ctrl :=
  Fintype.ofEquiv (Fin 10)
    { toFun := fun | 0 => .readCnt | 1 => .next | 2 => .prepAcc | 3 => .restoreAcc | 4 => .revBase
                   | 5 => .emitBase | 6 => .emitLen | 7 => .ask | 8 => .drain | 9 => .finish
      invFun := fun | .readCnt => 0 | .next => 1 | .prepAcc => 2 | .restoreAcc => 3 | .revBase => 4
                    | .emitBase => 5 | .emitLen => 6 | .ask => 7 | .drain => 8 | .finish => 9
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun c => by cases c <;> rfl }

abbrev Label := step.machine.Λ ⊕ Ctrl
abbrev Reg := step.machine.σ ⊕ Option Bool

def subPhase : StackPhaseLink.Phase step.machine.Γ step.machine.Λ step.machine.σ
    (Alphabet step) (Label step) (Reg step) where
  slot := .sub
  alphabet _ := rfl
  load := fun | .inl r => r | _ => step.machine.initialState
  save := .inl
  label := .inl
  stop := .inr .ask

private def bitOf (r : Reg step) : Bool := match r with | .inr (some b) => b | _ => false
private def someOf (r : Reg step) : Bool := match r with | .inr (some _) => true | _ => false
private def go (c : Ctrl) : TM2.Stmt (Alphabet step) (Label step) (Reg step) :=
  .load (fun _ => .inr none) (.goto fun _ => .inr c)
private def pushK0 (b : Reg step → Bool) (q : TM2.Stmt (Alphabet step) (Label step) (Reg step)) :
    TM2.Stmt (Alphabet step) (Label step) (Reg step) :=
  .push (.sub step.machine.k₀) (fun r => cast step.inputBool.symm (b r)) q

def ctrlCode : Ctrl → TM2.Stmt (Alphabet step) (Label step) (Reg step)
  | .readCnt =>
    .pop .inp (fun _ b => .inr b)
      (.branch (someOf step)
        (.branch (bitOf step) (.push .cnt (fun _ => true) (go step .readCnt)) (go step .next))
        (go step .finish))
  | .next =>
    .pop .cnt (fun _ b => .inr b)
      (.branch (someOf step) (go step .prepAcc) (go step .finish))
  | .prepAcc =>
    .pop .accRev (fun _ b => .inr b)
      (.branch (someOf step)
        (pushK0 step (bitOf step) (.push .tmp (bitOf step) (go step .prepAcc)))
        (go step .restoreAcc))
  | .restoreAcc =>
    .pop .tmp (fun _ b => .inr b)
      (.branch (someOf step) (.push .accRev (bitOf step) (go step .restoreAcc)) (go step .revBase))
  | .revBase =>
    .pop .inp (fun _ b => .inr b)
      (.branch (someOf step) (.push .tmp (bitOf step) (go step .revBase)) (go step .emitBase))
  | .emitBase =>
    .pop .tmp (fun _ b => .inr b)
      (.branch (someOf step)
        (.push .inp (bitOf step) (pushK0 step (bitOf step) (.push .len (fun _ => true) (go step .emitBase))))
        (pushK0 step (fun _ => false) (go step .emitLen)))
  | .emitLen =>
    .pop .len (fun _ b => .inr b)
      (.branch (someOf step) (pushK0 step (fun _ => true) (go step .emitLen))
        (.load (fun _ => .inl step.machine.initialState) (.goto fun _ => .inl step.machine.main)))
  | .ask => .halt
  | .drain =>
    .pop (.sub step.machine.k₁) (fun _ b => .inr (b.map (cast step.outputBool)))
      (.branch (someOf step) (go step .drain) (go step .next))
  | .finish =>
    .pop .accRev (fun _ b => .inr b)
      (.branch (someOf step) (.push .out (bitOf step) (go step .finish)) .halt)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
def machine : Machine where
  base := {
    K := Stack step
    k₀ := .inp
    k₁ := .out
    Γ := Alphabet step
    Λ := Label step
    main := .inr .readCnt
    σ := Reg step
    initialState := .inr none
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := fun | .inl l => StackPhaseLink.code (subPhase step) (step.machine.m l) | .inr c => ctrlCode step c }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  queryStack := .sub step.machine.k₁
  queryAlphabet := Equiv.cast step.outputBool
  calls := fun | .inr .ask => true | _ => false
  resume := fun
    | .inr .ask, b => .push .accRev (fun _ => b) (go step .drain)
    | _, _ => .halt

private def cfg (l : Option (Label step)) (r : Reg step)
    (sub : ∀ k, List (step.machine.Γ k)) (cnt inp accRev tmp len out : List Bool) :
    (machine step).base.Cfg :=
  ⟨l, r, fun
    | .sub k => sub k | .cnt => cnt | .inp => inp | .accRev => accRev
    | .tmp => tmp | .len => len | .out => out⟩

private def ctrlCfg (c : Ctrl) (sub : ∀ k, List (step.machine.Γ k))
    (cnt inp accRev tmp len out : List Bool) :=
  cfg step (some (.inr c)) (.inr none) sub cnt inp accRev tmp len out

private theorem cast_map_eq (xs : List Bool) :
    xs.map (cast step.inputBool.symm) = cast (congrArg List step.inputBool.symm) xs := by
  have h : ∀ {α : Type} (e : α = Bool) (xs : List Bool), xs.map (cast e.symm) = cast (congrArg List e.symm) xs := by
    rintro _ rfl xs; induction xs with | nil => rfl | cons x xs ih => simp [ih]
  exact h step.inputBool xs

private theorem cast_out_eq (xs : List Bool) :
    (cast (congrArg List step.outputBool.symm) xs).map (Equiv.cast step.outputBool) = xs := by
  have h : ∀ {α : Type} (e : α = Bool) (xs : List Bool), (cast (congrArg List e.symm) xs).map (Equiv.cast e) = xs := by
    rintro _ rfl xs; simp [cast_eq]
  exact h step.outputBool xs

private abbrev Tr (O : List Bool → Bool) (a b : (machine step).base.Cfg) (t : Nat) (qs : List (List Bool)) :=
  TraceWithin ((machine step).step O) (machine step).queryAt a b t qs

private theorem tr_trans {O : List Bool → Bool} {a b c : (machine step).base.Cfg} {t1 t2 : Nat}
    {q1 q2 : List (List Bool)} (h1 : Tr step O a b t1 q1) (h2 : Tr step O b c t2 q2) :
    Tr step O a c (t1 + t2) (q1 ++ q2) := by
  obtain ⟨n1, hn1, tr1⟩ := h1; obtain ⟨n2, hn2, tr2⟩ := h2
  refine ⟨n1 + n2, by omega, ?_⟩
  clear hn1 hn2
  induction tr1 with
  | refl => simpa using tr2
  | next hs _ ih =>
    rw [Nat.add_right_comm, List.append_assoc]
    exact .next hs (ih tr2)

private theorem tr_quiet {O : List Bool → Bool} {a b : (machine step).base.Cfg}
    (hs : (machine step).step O a = some b) (hq : (machine step).queryAt a = none) :
    Tr step O a b 1 [] := by
  refine ⟨1, le_rfl, ?_⟩
  have htr : Trace ((machine step).step O) (machine step).queryAt a b 1
      (((machine step).queryAt a).toList ++ []) := Trace.next hs (Trace.refl b)
  rwa [hq, Option.toList_none, List.append_nil] at htr

private theorem tr_weaken {O : List Bool → Bool} {a b : (machine step).base.Cfg} {t1 t2 : Nat}
    {qs : List (List Bool)} (h : Tr step O a b t1 qs) (hle : t1 ≤ t2) : Tr step O a b t2 qs :=
  let ⟨n, hn, tr⟩ := h; ⟨n, hn.trans hle, tr⟩

private theorem ctrl_eq (c1 c2 : Option (Label step)) (r1 r2 : Reg step)
    (sub1 sub2 : ∀ k, List (step.machine.Γ k))
    (cnt1 cnt2 inp1 inp2 acc1 acc2 tmp1 tmp2 len1 len2 out1 out2 : List Bool)
    (hsub : sub1 = sub2) (h1 : cnt1 = cnt2) (h2 : inp1 = inp2) (h3 : acc1 = acc2)
    (h4 : tmp1 = tmp2) (h5 : len1 = len2) (h6 : out1 = out2) (hl : c1 = c2) (hr : r1 = r2) :
    cfg step c1 r1 sub1 cnt1 inp1 acc1 tmp1 len1 out1 = cfg step c2 r2 sub2 cnt2 inp2 acc2 tmp2 len2 out2 := by
  subst_vars; rfl

local macro "fold_step" : tactic =>
  `(tactic| (apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s <;> (simp [Function.update]; try rfl)))

private theorem run_readCnt (O : List Bool → Bool) (n : Nat) (cnt w : List Bool) :
    Tr step O (ctrlCfg step .readCnt (fun _ => []) cnt (unary n ++ w) [] [] [] [])
      (ctrlCfg step .next (fun _ => []) (List.replicate n true ++ cnt) w [] [] [] []) (n + 1) [] := by
  induction n generalizing cnt with
  | zero =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .readCnt) _ _) = some _
    simp [ctrlCode, go, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg, unary]
    fold_step
  | succ n ih =>
    have hs : (machine step).step O (ctrlCfg step .readCnt (fun _ => []) cnt (unary (n + 1) ++ w) [] [] [] []) =
        some (ctrlCfg step .readCnt (fun _ => []) (true :: cnt) (unary n ++ w) [] [] [] []) := by
      change some (TM2.stepAux (ctrlCode step .readCnt) _ _) = some _
      simp [ctrlCode, go, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg, unary, List.replicate_succ]
      fold_step
    have h := tr_trans step (tr_quiet step hs rfl) (ih (true :: cnt))
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    exact tr_weaken step (by simpa using h) (by omega)

private theorem run_prepAcc (O : List Bool → Bool) (acc w dst tmp cnt : List Bool) :
    letI := step.machine.kDecidableEq
    Tr step O (ctrlCfg step .prepAcc (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w acc tmp [] [])
      (ctrlCfg step .restoreAcc (Function.update (fun _ => []) step.machine.k₀ ((acc.reverse ++ dst).map (cast step.inputBool.symm))) cnt w [] (acc.reverse ++ tmp) [] [])
      (acc.length + 1) [] := by
  induction acc generalizing dst tmp with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .prepAcc) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]
    fold_step
  | cons b acc ih =>
    have hs : (machine step).step O
        (ctrlCfg step .prepAcc (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w (b :: acc) tmp [] []) =
        some (ctrlCfg step .prepAcc (Function.update (fun _ => []) step.machine.k₀ ((b :: dst).map (cast step.inputBool.symm))) cnt w acc (b :: tmp) [] []) := by
      change some (TM2.stepAux (ctrlCode step .prepAcc) _ _) = some _
      simp only [ctrlCode, go, pushK0, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg, List.map_cons]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | sub k =>
        by_cases hk : k = step.machine.k₀
        · subst hk; simp [Function.update]; rfl
        · simp [Function.update, hk]; rfl
      | _ => simp [Function.update]; rfl
    have h := tr_trans step (tr_quiet step hs rfl) (ih (b :: dst) (b :: tmp))
    rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
    exact tr_weaken step (by simpa using h) (by simp; omega)

private theorem run_restoreAcc (O : List Bool → Bool) (sub : ∀ k, List (step.machine.Γ k))
    (cnt w tmp acc : List Bool) :
    Tr step O (ctrlCfg step .restoreAcc sub cnt w acc tmp [] [])
      (ctrlCfg step .revBase sub cnt w (tmp.reverse ++ acc) [] [] []) (tmp.length + 1) [] := by
  induction tmp generalizing acc with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .restoreAcc) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
  | cons b tmp ih =>
    have hs : (machine step).step O (ctrlCfg step .restoreAcc sub cnt w acc (b :: tmp) [] []) =
        some (ctrlCfg step .restoreAcc sub cnt w (b :: acc) tmp [] []) := by
      change some (TM2.stepAux (ctrlCode step .restoreAcc) _ _) = some _
      simp [ctrlCode, go, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
    have h := tr_trans step (tr_quiet step hs rfl) (ih (b :: acc))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact tr_weaken step (by simpa using h) (by simp; omega)

private theorem run_revBase (O : List Bool → Bool) (sub : ∀ k, List (step.machine.Γ k))
    (cnt w acc tmp : List Bool) :
    Tr step O (ctrlCfg step .revBase sub cnt w acc tmp [] [])
      (ctrlCfg step .emitBase sub cnt [] acc (w.reverse ++ tmp) [] []) (w.length + 1) [] := by
  induction w generalizing tmp with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .revBase) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
  | cons b w ih =>
    have hs : (machine step).step O (ctrlCfg step .revBase sub cnt (b :: w) acc tmp [] []) =
        some (ctrlCfg step .revBase sub cnt w acc (b :: tmp) [] []) := by
      change some (TM2.stepAux (ctrlCode step .revBase) _ _) = some _
      simp [ctrlCode, go, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
    have h := tr_trans step (tr_quiet step hs rfl) (ih (b :: tmp))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact tr_weaken step (by simpa using h) (by simp; omega)

private theorem run_emitBase (O : List Bool → Bool) (cnt w acc tmp dst ln : List Bool) :
    letI := step.machine.kDecidableEq
    Tr step O (ctrlCfg step .emitBase (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w acc tmp ln [])
      (ctrlCfg step .emitLen (Function.update (fun _ => []) step.machine.k₀ ((false :: (tmp.reverse ++ dst)).map (cast step.inputBool.symm))) cnt (tmp.reverse ++ w) acc [] (List.replicate tmp.length true ++ ln) [])
      (tmp.length + 1) [] := by
  induction tmp generalizing w dst ln with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .emitBase) _ _) = some _
    simp only [ctrlCode, go, pushK0, someOf, TM2.stepAux, cfg, ctrlCfg, List.reverse_nil, List.nil_append, List.map_cons,
      List.length_nil, List.replicate_zero]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | sub k =>
      by_cases hk : k = step.machine.k₀
      · subst hk; simp [Function.update]; rfl
      · simp [Function.update, hk]; rfl
    | _ => simp [Function.update]; rfl
  | cons b tmp ih =>
    have hs : (machine step).step O
        (ctrlCfg step .emitBase (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w acc (b :: tmp) ln []) =
        some (ctrlCfg step .emitBase (Function.update (fun _ => []) step.machine.k₀ ((b :: dst).map (cast step.inputBool.symm))) cnt (b :: w) acc tmp (true :: ln) []) := by
      change some (TM2.stepAux (ctrlCode step .emitBase) _ _) = some _
      simp only [ctrlCode, go, pushK0, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg, List.map_cons]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | sub k =>
        by_cases hk : k = step.machine.k₀
        · subst hk; simp [Function.update]; rfl
        · simp [Function.update, hk]; rfl
      | _ => simp [Function.update]; rfl
    have h := tr_trans step (tr_quiet step hs rfl) (ih (b :: w) (b :: dst) (true :: ln))
    have hrep : List.replicate tmp.length true ++ true :: ln = List.replicate (tmp.length + 1) true ++ ln := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep] at h
    rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
      List.length_cons]
    simp only [List.nil_append] at h
    exact tr_weaken step h (by omega)

private theorem run_emitLen (O : List Bool → Bool) (cnt w acc dst : List Bool) (m : Nat) :
    letI := step.machine.kDecidableEq
    Tr step O (ctrlCfg step .emitLen (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w acc [] (List.replicate m true) [])
      (cfg step (some (.inl step.machine.main)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₀ ((List.replicate m true ++ dst).map (cast step.inputBool.symm))) cnt w acc [] [] [])
      (m + 1) [] := by
  induction m generalizing dst with
  | zero =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .emitLen) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg]; fold_step
  | succ m ih =>
    have hs : (machine step).step O
        (ctrlCfg step .emitLen (Function.update (fun _ => []) step.machine.k₀ (dst.map (cast step.inputBool.symm))) cnt w acc [] (true :: List.replicate m true) []) =
        some (ctrlCfg step .emitLen (Function.update (fun _ => []) step.machine.k₀ ((true :: dst).map (cast step.inputBool.symm))) cnt w acc [] (List.replicate m true) []) := by
      change some (TM2.stepAux (ctrlCode step .emitLen) _ _) = some _
      simp only [ctrlCode, go, pushK0, someOf, TM2.stepAux, cfg, ctrlCfg, List.map_cons]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | sub k =>
        by_cases hk : k = step.machine.k₀
        · subst hk; simp [Function.update]; rfl
        · simp [Function.update, hk]; rfl
      | _ => simp [Function.update]; rfl
    have h := tr_trans step (tr_quiet step hs rfl) (ih (true :: dst))
    have hmap : List.replicate (m + 1) true ++ dst = List.replicate m true ++ true :: dst := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hmap]
    rw [List.replicate_succ (n := m)]
    exact tr_weaken step (by simpa only [List.nil_append, List.map_append, List.map_cons] using h) (by omega)

private theorem run_drain (O : List Bool → Bool) (xs : List (step.machine.Γ step.machine.k₁))
    (cnt w acc : List Bool) :
    letI := step.machine.kDecidableEq
    Tr step O (ctrlCfg step .drain (Function.update (fun _ => []) step.machine.k₁ xs) cnt w acc [] [] [])
      (ctrlCfg step .next (fun _ => []) cnt w acc [] [] []) (xs.length + 1) [] := by
  induction xs with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .drain) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | sub k =>
      by_cases hk : k = step.machine.k₁
      · subst hk; simp only [Function.update, ↓reduceDIte]; rfl
      · simp [Function.update, hk]; rfl
    | _ => simp [Function.update]; rfl
  | cons x xs ih =>
    have hs : (machine step).step O
        (ctrlCfg step .drain (Function.update (fun _ => []) step.machine.k₁ (x :: xs)) cnt w acc [] [] []) =
        some (ctrlCfg step .drain (Function.update (fun _ => []) step.machine.k₁ xs) cnt w acc [] [] []) := by
      change some (TM2.stepAux (ctrlCode step .drain) _ _) = some _
      simp only [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg, Function.update_self]
      apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
      | sub k =>
        by_cases hk : k = step.machine.k₁
        · subst hk; simp [Function.update]; rfl
        · simp [Function.update, hk]; rfl
      | _ => simp [Function.update]; rfl
    exact tr_weaken step (by simpa using tr_trans step (tr_quiet step hs rfl) ih) (by simp; omega)

private theorem run_finish (O : List Bool → Bool) (w acc out : List Bool) :
    Tr step O (ctrlCfg step .finish (fun _ => []) [] w acc [] [] out)
      (cfg step none (.inr none) (fun _ => []) [] w [] [] [] (acc.reverse ++ out)) (acc.length + 1) [] := by
  induction acc generalizing out with
  | nil =>
    refine tr_quiet step ?_ rfl
    change some (TM2.stepAux (ctrlCode step .finish) _ _) = some _
    simp only [ctrlCode, someOf, TM2.stepAux, cfg, List.reverse_nil, List.nil_append]
    fold_step
  | cons b acc ih =>
    have hs : (machine step).step O (ctrlCfg step .finish (fun _ => []) [] w (b :: acc) [] [] out) =
        some (ctrlCfg step .finish (fun _ => []) [] w acc [] [] (b :: out)) := by
      change some (TM2.stepAux (ctrlCode step .finish) _ _) = some _
      simp [ctrlCode, go, someOf, bitOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
    have h := tr_trans step (tr_quiet step hs rfl) (ih (b :: out))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact tr_weaken step (by simpa using h) (by simp; omega)

private theorem run_sub (O : List Bool → Bool) (cnt w acc input : List Bool) :
    letI := step.machine.kDecidableEq
    Tr step O
      (cfg step (some (.inl step.machine.main)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₀ (input.map (cast step.inputBool.symm))) cnt w acc [] [] [])
      (cfg step (some (.inr .ask)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) (step.generate input))) cnt w acc [] [] [])
      (step.clock.eval input.length) [] := by
  let fr : ∀ s, List (Alphabet step s) := fun
    | .sub _ => [] | .cnt => cnt | .inp => w | .accRev => acc | _ => []
  have hinj : Function.Injective (subPhase step).slot := fun _ _ e => by cases e; rfl
  obtain ⟨gRun⟩ := step.runs input
  have haux : ∀ k (a b : step.machine.Cfg),
      (flip Option.bind step.machine.step)^[k] (some a) = some b →
      Trace ((machine step).step O) (machine step).queryAt
        (StackPhaseLink.image (subPhase step) fr a) (StackPhaseLink.image (subPhase step) fr b) k [] := by
    intro k; induction k with
    | zero => intro a b h; cases Option.some.inj h; exact .refl _
    | succ k ih =>
      intro a b h
      rw [Function.iterate_succ_apply] at h
      dsimp only [flip, Option.bind_some] at h
      cases ha : step.machine.step a with
      | none =>
        rw [ha] at h
        have hnone : ∀ m, (flip Option.bind step.machine.step)^[m] none = none := fun m => by
          induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone] at h; cases h
      | some mid =>
        rw [ha] at h
        rcases a with ⟨la, ra, sa⟩; cases la with
        | none => cases ha
        | some la =>
          have hs : (machine step).step O (StackPhaseLink.image (subPhase step) fr ⟨some la, ra, sa⟩) =
              some (StackPhaseLink.image (subPhase step) fr mid) :=
            StackPhaseLink.embed_step (subPhase step) hinj (fun _ => rfl) fr
              step.machine.m (machine step).base.m (fun _ => rfl) ha
          exact .next hs (ih mid b h)
  have htr0 := haux gRun.steps _ _ gRun.evals_in_steps
  have h1 : StackPhaseLink.image (subPhase step) fr (initList step.machine (cast (congrArg List step.inputBool.symm) input)) =
      cfg step (some (.inl step.machine.main)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₀ (input.map (cast step.inputBool.symm))) cnt w acc [] [] [] := by
    apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | sub k =>
      refine (StackPhaseLink.place_here (subPhase step) hinj fr _ k).trans ?_
      rw [cast_map_eq]; dsimp [StackPhaseLink.encodeTape, initList, Function.update]
      split_ifs with hk <;> (try subst hk) <;> rfl
    | _ => exact StackPhaseLink.place_other (subPhase step) fr _ _ (by rintro ⟨_, e⟩; cases e)
  have h2 : StackPhaseLink.image (subPhase step) fr (haltList step.machine (cast (congrArg List step.outputBool.symm) (step.generate input))) =
      cfg step (some (.inr .ask)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) (step.generate input))) cnt w acc [] [] [] := by
    apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | sub k =>
      refine (StackPhaseLink.place_here (subPhase step) hinj fr _ k).trans ?_
      dsimp [StackPhaseLink.encodeTape, haltList, Function.update]
      split_ifs with hk <;> (try subst hk) <;> rfl
    | _ => exact StackPhaseLink.place_other (subPhase step) fr _ _ (by rintro ⟨_, e⟩; cases e)
  exact ⟨gRun.steps, gRun.steps_le_m, by rw [← h1, ← h2]; exact htr0⟩

private noncomputable def roundTime (n m : Nat) : Nat :=
  3 * m + 2 * n + step.clock.eval (2 * m + 1 + n) + step.queryClock.eval (2 * m + 1 + n) + 8

private theorem run_round (O : List Bool → Bool) (rem : Nat) (w : List Bool) (r cap : Nat) (hr : r ≤ cap) :
    let acc := seq step.generate O w r
    Tr step O (ctrlCfg step .next (fun _ => []) (List.replicate (rem + 1) true) w acc.reverse [] [] [])
      (ctrlCfg step .next (fun _ => []) (List.replicate rem true) w (seq step.generate O w (r + 1)).reverse [] [] [])
      (roundTime step cap w.length) [step.generate (frame w acc)] := by
  let acc := seq step.generate O w r
  let inp := frame w acc
  have h1 : (machine step).step O (ctrlCfg step .next (fun _ => []) (true :: List.replicate rem true) w acc.reverse [] [] []) =
      some (ctrlCfg step .prepAcc (Function.update (fun _ => []) step.machine.k₀ []) (List.replicate rem true) w acc.reverse [] [] []) := by
    change some (TM2.stepAux (ctrlCode step .next) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]
    apply congrArg some; apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | sub k => simp [Function.update]; try rfl
    | _ => simp [Function.update]; try rfl
  have h2 := run_prepAcc step O acc.reverse w [] [] (List.replicate rem true)
  simp only [List.map_nil, List.reverse_reverse, List.append_nil] at h2
  have h3 := run_restoreAcc step O (Function.update (fun _ => []) step.machine.k₀ (acc.map (cast step.inputBool.symm))) (List.replicate rem true) w acc []
  simp only [List.append_nil] at h3
  have h4 := run_revBase step O (Function.update (fun _ => []) step.machine.k₀ (acc.map (cast step.inputBool.symm))) (List.replicate rem true) w acc.reverse []
  simp only [List.append_nil] at h4
  have h5 := run_emitBase step O (List.replicate rem true) [] acc.reverse w.reverse acc []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  have h6 := run_emitLen step O (List.replicate rem true) w acc.reverse (false :: (w ++ acc)) w.length
  have h7 := run_sub step O (List.replicate rem true) w acc.reverse inp
  have h7' : List.replicate w.length true ++ false :: (w ++ acc) = inp := by simp [inp, frame, unary]
  rw [h7'] at h6
  let q := step.generate inp
  have hask : (machine step).step O
      (cfg step (some (.inr .ask)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
        (List.replicate rem true) w acc.reverse [] [] []) =
      some (ctrlCfg step .drain
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
        (List.replicate rem true) w (O q :: acc.reverse) [] [] []) := by
    change some (TM2.stepAux ((machine step).resume (.inr .ask) (O ((Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q) step.machine.k₁).map (Equiv.cast step.outputBool)))) _ _) = some _
    rw [Function.update_self, cast_out_eq]
    simp only [machine, go, TM2.stepAux, cfg, ctrlCfg]; fold_step
  have hqAt : (machine step).queryAt
      (cfg step (some (.inr .ask)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
        (List.replicate rem true) w acc.reverse [] [] []) = some q := by
    change some ((Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q) step.machine.k₁).map (Equiv.cast step.outputBool)) = some q
    rw [Function.update_self, cast_out_eq]
  have h8 : Tr step O
      (cfg step (some (.inr .ask)) (.inl step.machine.initialState)
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
        (List.replicate rem true) w acc.reverse [] [] [])
      (ctrlCfg step .drain
        (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
        (List.replicate rem true) w (O q :: acc.reverse) [] [] []) 1 [q] := by
    refine ⟨1, le_rfl, ?_⟩
    have ht : Trace ((machine step).step O) (machine step).queryAt
        (cfg step (some (.inr .ask)) (.inl step.machine.initialState)
          (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
          (List.replicate rem true) w acc.reverse [] [] [])
        (ctrlCfg step .drain
          (Function.update (fun _ => []) step.machine.k₁ (cast (congrArg List step.outputBool.symm) q))
          (List.replicate rem true) w (O q :: acc.reverse) [] [] []) 1
        (((machine step).queryAt _).toList ++ []) := Trace.next hask (Trace.refl _)
    rwa [hqAt, Option.toList_some, List.append_nil] at ht
  have h9 := run_drain step O (cast (congrArg List step.outputBool.symm) q) (List.replicate rem true) w (O q :: acc.reverse)
  have hqlen : (cast (congrArg List step.outputBool.symm) q).length = q.length := by
    have : ∀ {α : Type} (e : α = Bool) (xs : List Bool), (cast (congrArg List e.symm) xs).length = xs.length := by
      rintro _ rfl _; rfl
    exact this step.outputBool q
  have hall := tr_trans step (tr_trans step (tr_trans step (tr_trans step (tr_trans step
    (tr_trans step (tr_trans step (tr_trans step (tr_quiet step h1 rfl) h2) h3) h4) h5) h6) h7) h8) h9
  have hacc : (seq step.generate O w (r + 1)).reverse = O q :: acc.reverse := by simp [seq, acc, q, inp]
  rw [hacc]
  have hilen : inp.length ≤ 2 * w.length + 1 + cap := by
    simp only [inp, frame, List.length_append, unary_length, acc, seq_length]; omega
  have hcl : step.clock.eval inp.length ≤ step.clock.eval (2 * w.length + 1 + cap) :=
    nat_polynomial_eval_monotone step.clock hilen
  have hql : q.length ≤ step.queryClock.eval (2 * w.length + 1 + cap) :=
    (IndexedGenerator.output_length step inp).trans (nat_polynomial_eval_monotone step.queryClock hilen)
  exact tr_weaken step (by simpa [List.replicate_succ] using hall)
    (by simp only [acc, seq_length, hqlen, roundTime]; omega)

theorem traced_run (O : List Bool → Bool) (n : Nat) (w : List Bool) :
    ∃ c, TraceWithin ((machine step).step O) (machine step).queryAt
      (initial (machine step) (unary n ++ w)) c
      (n * roundTime step n w.length + 2 * n + 3) (queries step.generate O w n) ∧
      c.l = none ∧ (c.stk (machine step).base.k₁).map (machine step).outputAlphabet = seq step.generate O w n := by
  have hinit : initial (machine step) (unary n ++ w) =
      ctrlCfg step .readCnt (fun _ => []) [] (unary n ++ w) [] [] [] [] := by
    apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | inp =>
      change List.map (fun b : Bool => b) (unary n ++ w) = unary n ++ w
      exact List.map_id' _
    | _ => rfl
  have h1 := run_readCnt step O n [] w
  simp only [List.append_nil] at h1
  have hloop : ∀ r (hr : r ≤ n),
      Tr step O (ctrlCfg step .next (fun _ => []) (List.replicate (n - r) true) w (seq step.generate O w r).reverse [] [] [])
        (ctrlCfg step .next (fun _ => []) [] w (seq step.generate O w n).reverse [] [] [])
        ((n - r) * roundTime step n w.length)
        ((queries step.generate O w n).drop r) := by
    suffices aux : ∀ rem r, r + rem = n →
        Tr step O (ctrlCfg step .next (fun _ => []) (List.replicate rem true) w (seq step.generate O w r).reverse [] [] [])
          (ctrlCfg step .next (fun _ => []) [] w (seq step.generate O w n).reverse [] [] [])
          (rem * roundTime step n w.length)
          ((queries step.generate O w n).drop r) from fun r hr => aux (n - r) r (by omega)
    intro rem; induction rem with
    | zero =>
      intro r hr
      have hrn : r = n := by omega
      subst hrn
      simp only [List.replicate_zero, Nat.zero_mul, List.drop_eq_nil_of_le (queries_length step.generate O w r).le]
      exact ⟨0, le_rfl, .refl _⟩
    | succ rem ih =>
      intro r hr
      have hstep := run_round step O rem w r n (by omega)
      have hrest := ih (r + 1) (by omega)
      have hcomb := tr_trans step hstep hrest
      have hdrop : [step.generate (frame w (seq step.generate O w r))] ++ (queries step.generate O w n).drop (r + 1) =
          (queries step.generate O w n).drop r := by
        have hget : ∀ m, r < m → (queries step.generate O w m)[r]?.getD [] = step.generate (frame w (seq step.generate O w r)) := by
          intro m; induction m with
          | zero => omega
          | succ m ihm =>
            intro hrm
            rw [queries]
            by_cases he : r = m
            · subst he; rw [List.getElem?_append_right (queries_length _ _ _ _).le]
              simp [queries_length]
            · rw [List.getElem?_append_left (by rw [queries_length]; omega)]
              exact ihm (by omega)
        have hlt : r < (queries step.generate O w n).length := by rw [queries_length]; omega
        rw [List.drop_eq_getElem_cons hlt, List.singleton_append]
        congr 1; have := hget n (by omega); rw [List.getElem?_eq_getElem hlt, Option.getD_some] at this; exact this.symm
      rw [hdrop] at hcomb
      exact tr_weaken step hcomb (by rw [Nat.succ_mul, Nat.add_comm])
  have h2 := hloop 0 (Nat.zero_le n)
  simp only [Nat.sub_zero, seq, List.reverse_nil, List.drop_zero] at h2
  have h3 : (machine step).step O (ctrlCfg step .next (fun _ => []) [] w (seq step.generate O w n).reverse [] [] []) =
      some (ctrlCfg step .finish (fun _ => []) [] w (seq step.generate O w n).reverse [] [] []) := by
    change some (TM2.stepAux (ctrlCode step .next) _ _) = some _
    simp [ctrlCode, go, someOf, TM2.stepAux, cfg, ctrlCfg]; fold_step
  have h4 := run_finish step O w (seq step.generate O w n).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, seq_length] at h4
  have hall := tr_trans step (tr_trans step (tr_trans step h1 h2) (tr_quiet step h3 rfl)) h4
  rw [← hinit] at hall
  refine ⟨cfg step none (.inr none) (fun _ => []) [] w [] [] [] (seq step.generate O w n),
    tr_weaken step (by simpa using hall) (by omega), rfl, ?_⟩
  change List.map (fun b : Bool => b) (seq step.generate O w n) = seq step.generate O w n
  exact List.map_id' _

end OracleFold

private theorem postCompose_traced (A : Machine) (G : Generator) {O : List Bool → Bool}
    {x mid : List Bool} {t : Nat} {qs : List (List Bool)} {c : A.base.Cfg}
    (htr : TraceWithin (A.step O) A.queryAt (initial A x) c t qs)
    (hhalt : c.l = none) (hout : (c.stk A.base.k₁).map A.outputAlphabet = mid) :
    ∃ d, TraceWithin ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt
      (initial (PostCompose.machine A G) x) d (t + G.clock.eval mid.length + 2 * mid.length + 2) qs ∧
      d.l = none ∧ (d.stk (PostCompose.machine A G).base.k₁).map (PostCompose.machine A G).outputAlphabet = G.generate mid := by
  have hinj : Function.Injective (PostCompose.p1 A G).slot := fun _ _ e => by cases e; rfl
  obtain ⟨d, ⟨run⟩, hdhalt, hdout⟩ := PostCompose.returns A G ⟨c, htr.to_run, hhalt, hout⟩
  -- Use `TraceWithin.of_run`? Wait: we need exact `qs`, so lift `htr` through `p1` (preserving `qs`) and run the quiet tail!
  have hlift : ∀ {k qs'} (a b : A.base.Cfg),
      Trace (A.step O) A.queryAt a b k qs' →
      Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt
        (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) a)
        (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) b) k qs' := by
    intro k qs' a b h; induction h with
    | refl => exact .refl _
    | @next a b c n qs' hs rest ih =>
      rcases a with ⟨la, ra, sa⟩; cases la with
      | none => cases hs
      | some la =>
        have hst : (PostCompose.machine A G).step O
            (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) ⟨some la, ra, sa⟩) =
            some (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) b) := by
          cases hc : A.calls la with
          | false =>
            have hb : A.base.step ⟨some la, ra, sa⟩ = some b := by dsimp only [Machine.step] at hs; rw [hc] at hs; exact hs
            dsimp only [Machine.step, PostCompose.machine, StackPhaseLink.image, Option.elim_some, PostCompose.p1]
            rw [hc]
            exact StackPhaseLink.embed_step (PostCompose.p1 A G) hinj (fun _ => rfl) (fun _ => [])
              A.base.m (PostCompose.instructions A G) (fun _ => rfl) hb
          | true =>
            have hq : ((StackPhaseLink.place (PostCompose.p1 A G) (fun _ => []) sa)
                ((PostCompose.p1 A G).slot A.queryStack)).map A.queryAlphabet =
                (sa A.queryStack).map A.queryAlphabet := by rw [StackPhaseLink.place_here _ hinj]; rfl
            dsimp only [Machine.step] at hs; rw [hc] at hs
            rw [← Option.some.inj hs]
            dsimp only [Machine.step, PostCompose.machine, StackPhaseLink.image, Option.elim_some, PostCompose.p1]
            rw [hc]
            change some (TM2.stepAux (StackPhaseLink.code (PostCompose.p1 A G) (A.resume la
              (O (((StackPhaseLink.place (PostCompose.p1 A G) (fun _ => []) sa)
                ((PostCompose.p1 A G).slot A.queryStack)).map A.queryAlphabet)))) _ _) = _
            rw [hq]
            exact congrArg some (StackPhaseLink.code_aux (PostCompose.p1 A G) hinj (fun _ => rfl) _ _ _ _)
        have hqeq : (PostCompose.machine A G).queryAt
            (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) ⟨some la, ra, sa⟩) =
            A.queryAt ⟨some la, ra, sa⟩ := by
          change (if A.calls la then some (((StackPhaseLink.place (PostCompose.p1 A G) (fun _ => []) sa)
            ((PostCompose.p1 A G).slot A.queryStack)).map A.queryAlphabet) else none) = _
          rw [StackPhaseLink.place_here _ hinj]; rfl
        rw [← hqeq]; exact .next hst ih
  -- Build tail via `PostCompose.returns` on a 0-step trivial machine? Simpler: `calls = false` is invariant after `.toRev`!
  let tailPred (cfg : (PostCompose.machine A G).base.Cfg) : Prop :=
    ∀ l, cfg.l ≠ some (.first l)
  have htail : ∀ k (a b : (PostCompose.machine A G).base.Cfg), tailPred a →
      (flip Option.bind ((PostCompose.machine A G).step O))^[k] (some a) = some b →
      Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt a b k [] := by
    intro k; induction k with
    | zero => intro a b _ h; cases Option.some.inj h; exact .refl _
    | succ k ih =>
      intro a b ha h
      rw [Function.iterate_succ_apply] at h
      dsimp only [flip, Option.bind_some] at h
      cases hs : (PostCompose.machine A G).step O a with
      | none =>
        rw [hs] at h
        have hnone : ∀ m, (flip Option.bind ((PostCompose.machine A G).step O))^[m] none = none := fun m => by
          induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone] at h; cases h
      | some m =>
        rw [hs] at h
        have hq : (PostCompose.machine A G).queryAt a = none := by
          rcases a with ⟨la, _, _⟩; cases la with
          | none => rfl
          | some la => cases la with
            | first l => exact (ha l rfl).elim
            | toRev | toSecond | second _ => rfl
        have hm : tailPred m := by
          rcases a with ⟨la, ra, sa⟩; cases la with
          | none => cases hs
          | some la => cases la with
            | first l => exact (ha l rfl).elim
            | toRev =>
              dsimp only [Machine.step, PostCompose.machine, PostCompose.instructions, FinTM2.step, TM2.step, TM2.stepAux, Option.elim_some] at hs
              cases hq : sa (.first A.base.k₁) with
              | nil =>
                rw [hq] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                rw [← Option.some.inj hs]; intro l e; cases e
              | cons b tl =>
                rw [hq] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                rw [← Option.some.inj hs]; intro l e; cases e
            | toSecond =>
              dsimp only [Machine.step, PostCompose.machine, PostCompose.instructions, FinTM2.step, TM2.step, TM2.stepAux, Option.elim_some] at hs
              cases hq : sa .rev with
              | nil =>
                rw [hq] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                rw [← Option.some.inj hs]; intro l e; cases e
              | cons b tl =>
                rw [hq] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                rw [← Option.some.inj hs]; intro l e; cases e
            | second l2 =>
              have haux : ∀ (q : TM2.Stmt G.machine.Γ G.machine.Λ G.machine.σ) r s,
                  ∀ l, (TM2.stepAux (PostCompose.liftSecond A G q) r s).l ≠ some (.first l) := by
                intro q; induction q with
                | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => intro r s; exact ih _ _
                | branch f _ _ h1 h2 =>
                  intro r s; dsimp only [PostCompose.liftSecond, TM2.stepAux]
                  cases f ((PostCompose.p2 A G).load r) <;> [exact h2 _ _; exact h1 _ _]
                | goto _ => intro _ _ _ e; cases e
                | halt => intro _ _ _ e; cases e
              have := Option.some.inj hs; rw [← this]; exact haux _ _ _
        have : ([] : List (List Bool)) = ((PostCompose.machine A G).queryAt a).toList ++ [] := by simp [hq]
        rw [this]; exact .next hs (ih m b hm h)
  -- Recover the 0-query prefix run of length `n1` inside `run` (by determinism).
  obtain ⟨n1, hn1, tr1⟩ := htr
  have htr1' := hlift _ _ tr1
  have hinit : StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) (initial A x) =
      initial (PostCompose.machine A G) x := by
    apply congrArg (TM2.Cfg.mk _ _); funext s; cases s with
    | first k =>
      refine (StackPhaseLink.place_here (PostCompose.p1 A G) hinj (fun _ => []) _ k).trans ?_
      dsimp only [StackPhaseLink.encodeTape, initial, initList, PostCompose.machine, PostCompose.p1, Function.update]
      by_cases hk : k = A.base.k₀
      · subst hk; simp only [↓reduceDIte]; rfl
      · simp only [hk, ↓reduceDIte, PostCompose.Stack.first.injEq]; rfl
    | _ =>
      refine (StackPhaseLink.place_other (PostCompose.p1 A G) (fun _ => []) _ _ (by rintro ⟨_, e⟩; cases e)).trans ?_
      rfl
  have htr1'' : Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt
      (initial (PostCompose.machine A G) x) (StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) c) n1 qs :=
    hinit ▸ htr1'
  let midCfg := StackPhaseLink.image (PostCompose.p1 A G) (fun _ => []) c
  have htr_ev : ∀ {α : Type} {st : α → Option α} {qa : α → Option (List Bool)} {a b : α} {k qs'},
      Trace st qa a b k qs' → (flip Option.bind st)^[k] (some a) = some b := by
    intro α st qa a b k qs' h; induction h with
    | refl => rfl
    | next hs _ ih => rw [Function.iterate_succ_apply, flip, Option.bind_some, hs]; exact ih
  have hev1 := htr_ev htr1''
  have htot := run.evals_in_steps
  rw [show (bind : Option _ → _ → _) = Option.bind from rfl] at htot
  have hle_steps : n1 ≤ run.steps := by
    by_contra hgt
    have hrem : n1 = run.steps + (n1 - run.steps) := by omega
    rw [hrem, Nat.add_comm, Function.iterate_add_apply, htot] at hev1
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show n1 - run.steps ≠ 0 by omega)
    rw [hr, Function.iterate_succ_apply, flip, Option.bind_some] at hev1
    have hdnone : (PostCompose.machine A G).step O d = none := by rcases d with ⟨ld, _, _⟩; cases hdhalt; rfl
    rw [hdnone] at hev1
    have hnone : ∀ m, (flip Option.bind ((PostCompose.machine A G).step O))^[m] none = none := by
      intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
    rw [hnone] at hev1; cases hev1
  have hrem : run.steps = (run.steps - n1) + n1 := by omega
  rw [hrem, Function.iterate_add_apply, hev1] at htot
  have hmidP : tailPred midCfg := by
    rcases c with ⟨lc, _, _⟩; cases hhalt; intro l e; cases e
  have htr2 := htail (run.steps - n1) midCfg d hmidP htot
  have hcomb : ∀ {k1 k2 q1 q2} {a b c : (PostCompose.machine A G).base.Cfg},
      Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt a b k1 q1 →
      Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt b c k2 q2 →
      Trace ((PostCompose.machine A G).step O) (PostCompose.machine A G).queryAt a c (k1 + k2) (q1 ++ q2) := by
    intro k1 k2 q1 q2 a b c t1 t2; induction t1 with
    | refl => simpa using t2
    | next hs _ ih => rw [Nat.add_right_comm, List.append_assoc]; exact .next hs (ih t2)
  refine ⟨d, ⟨n1 + (run.steps - n1), by have := run.steps_le_m; omega, ?_⟩, hdhalt, hdout⟩
  simpa using hcomb htr1'' htr2

private theorem precompose_traced (prep : Generator) (B : Machine) {O : List Bool → Bool}
    {x y z : List Bool} {t : Nat} {qs : List (List Bool)} {c : B.base.Cfg}
    (hgen : prep.generate x = y)
    (htr : TraceWithin (B.step O) B.queryAt (initial B y) c t qs)
    (hhalt : c.l = none) (hout : (c.stk B.base.k₁).map B.outputAlphabet = z) :
    ∃ d, TraceWithin ((BitQuerySubstitution.front prep B).step O)
      (BitQuerySubstitution.front prep B).queryAt (initial (BitQuerySubstitution.front prep B) x)
      d (prep.clock.eval x.length + t + 2 * y.length + 4) qs ∧
      d.l = none ∧ (d.stk (BitQuerySubstitution.front prep B).base.k₁).map
        (BitQuerySubstitution.front prep B).outputAlphabet = z := by
  let A := timedGenerator prep
  have hfirst : TM2OutputsInTime A.tm (x.map A.inputAlphabet.symm)
      (some (y.map A.outputAlphabet.symm)) (prep.clock.eval x.length) := hgen ▸ A.outputsFun x
  have hfull := BitOraclePrecompose.precompose_trace (A := A.tm) (B := B) (oracle := O)
    (input := A.inputAlphabet) (output := A.outputAlphabet) _ y c hhalt _ _ qs hfirst htr
  exact ⟨_, hfull, rfl, (congrArg (fun s => s.map B.outputAlphabet)
    (BitOraclePrecompose.second_stack c B.base.k₁)).trans hout⟩

/-- §E.7.1: Polynomial-time adaptive oracle machine (with `Σ₂ᴾ` oracle `CounterexamplePrefix`)
making at most `3 * F.q` queries and outputting a valid RV counterexample whenever
`¬ RelativeValid G F`. -/
theorem counterexampleSearch_machine :
    ∃ (M : Machine) (time : Polynomial Nat),
      ∀ (F : RawSystem) (G : Signs F.q), ¬ RelativeValid G.graph F.system →
        ∃ (out : List Bool) (qs : List (List Bool)) (c : M.base.Cfg),
          TraceWithin (M.step (characteristic CounterexamplePrefix)) M.queryAt
            (initial M (encodeGraphInstance F G)) c (time.eval (encodeGraphInstance F G).length) qs ∧
          c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = out ∧
          qs.length ≤ 3 * F.q ∧
          ∃ (i : Fin F.q) (x y : Transcript F.q),
            IsRVCounterexample F.system G.graph i x y ∧ out = encodeCounterexample i x y := by
  let idW := Writes.input (id : List Bool → List Bool)
  -- `step` maps `frame w acc` to `frame w (acc ++ [true])`.
  obtain ⟨step, hstep⟩ := (idW.append (Writes.fixed id [true]))
  -- `prep` maps `encodeGraphInstance F G` to `unary (3 * F.q) ++ encodeGraphInstance F G`.
  have hfl := idW.ones
  have hfBits := (idW.drop (hfl.add (Counts.constant id 1))).take hfl
  have hq := hfBits.ones
  obtain ⟨prep, hprep⟩ := (((Counts.constant id 3).mul hq).unary).append idW
  let M := BitQuerySubstitution.front prep (OracleFold.machine step)
  let nPoly : Polynomial Nat := C 3 * X
  let midLen : Polynomial Nat := nPoly + 1 + X
  let rLen : Polynomial Nat := C 2 * X + 1 + nPoly
  let foldTime : Polynomial Nat :=
    nPoly * (C 3 * X + C 2 * nPoly + step.clock.comp rLen + step.queryClock.comp rLen + C 8) + C 2 * nPoly + C 3
  let time : Polynomial Nat := prep.clock + foldTime + C 2 * midLen + C 4
  refine ⟨M, time, fun F G hbad => ?_⟩
  let w := encodeGraphInstance F G
  have hqW : (indexOnes.apply false ((w.drop ((indexOnes.apply false w).length + 1)).take (indexOnes.apply false w).length)).length = F.q := by
    have h1 := readUnary_some_vals (readUnary_encode F.encode.length (F.encode ++ encodeSigns G))
    have h2 := readUnary_some_vals (readUnary_encode F.q (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i))))
    have hwE : w = unary F.encode.length ++ (F.encode ++ encodeSigns G) := by simp [w, encodeGraphInstance, frame, List.append_assoc]
    have hfE : F.encode = unary F.q ++ (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i))) := by
      simp [RawSystem.encode, List.append_assoc]
    rw [hwE, h1.1, h1.2, List.take_left, hfE, h2.1]
  have hprepW : prep.generate w = unary (3 * F.q) ++ w := by
    have := hprep w; simpa [hqW] using this
  have hseq : ∀ s, OracleFold.seq step.generate (characteristic CounterexamplePrefix) w s =
      searchCounterexampleAux F G s := by
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      have hst : step.generate (frame w (searchCounterexampleAux F G s)) =
          frame w (searchCounterexampleAux F G s) ++ [true] := hstep _
      dsimp only [OracleFold.seq]
      rw [ih, hst]
      dsimp only [searchCounterexampleAux]
      exact congrArg (fun b => searchCounterexampleAux F G s ++ [b])
        (Bool.eq_iff_iff.mpr (by
          simp only [characteristic]
          rw [@decide_eq_true_eq _ (Classical.propDecidable _), @decide_eq_true_eq _ (Classical.propDecidable _)]
          simp only [encodeCounterexamplePrefix, w, frame, List.append_assoc]))
  obtain ⟨c0, htr0, hh0, ho0⟩ := OracleFold.traced_run step (characteristic CounterexamplePrefix) (3 * F.q) w
  obtain ⟨d, htr, hdh, hdo⟩ := precompose_traced prep (OracleFold.machine step) hprepW htr0 hh0 ho0
  have hqLe : F.q ≤ w.length := by
    have := rawSystem_q_le_len F
    have : F.encode.length ≤ w.length := by simp [w, encodeGraphInstance, frame]; omega
    omega
  obtain ⟨n', hn', tr'⟩ := htr
  obtain ⟨i, x, y, hce, henc⟩ := searchCounterexampleAux_spec F G hbad
  refine ⟨searchCounterexampleAux F G (3 * F.q), OracleFold.queries step.generate (characteristic CounterexamplePrefix) w (3 * F.q),
    d, ⟨n', hn'.trans ?_, tr'⟩, hdh, hseq (3 * F.q) ▸ hdo,
    (OracleFold.queries_length _ _ _ _).le, i, x, y, hce, henc⟩
  have hrl : 2 * w.length + 1 + 3 * F.q ≤ rLen.eval w.length := by simp [rLen, nPoly]; omega
  have hcl : step.clock.eval (2 * w.length + 1 + 3 * F.q) ≤ step.clock.eval (rLen.eval w.length) :=
    nat_polynomial_eval_monotone step.clock hrl
  have hql : step.queryClock.eval (2 * w.length + 1 + 3 * F.q) ≤ step.queryClock.eval (rLen.eval w.length) :=
    nat_polynomial_eval_monotone step.queryClock hrl
  have hrt : OracleFold.roundTime step (3 * F.q) w.length ≤
      (C 3 * X + C 2 * nPoly + step.clock.comp rLen + step.queryClock.comp rLen + C 8).eval w.length := by
    simp only [OracleFold.roundTime, eval_add, eval_mul, eval_C, eval_X, eval_comp, nPoly] at *; omega
  have hmul := Nat.mul_le_mul (show 3 * F.q ≤ nPoly.eval w.length by simp [nPoly]; omega) hrt
  simp only [time, foldTime, midLen, nPoly, List.length_append, unary_length,
    eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp] at hmul ⊢
  linarith

private def liftStmt (B : Machine) :
    TM2.Stmt B.base.Γ B.base.Λ B.base.σ → TM2.Stmt B.base.Γ (Option B.base.Λ) (Option B.base.σ)
  | .push k f q => .push k (fun r => f (r.getD B.base.initialState)) (liftStmt B q)
  | .peek k f q => .peek k (fun r o => some (f (r.getD B.base.initialState) o)) (liftStmt B q)
  | .pop k f q => .pop k (fun r o => some (f (r.getD B.base.initialState) o)) (liftStmt B q)
  | .load f q => .load (fun r => some (f (r.getD B.base.initialState))) (liftStmt B q)
  | .branch f q1 q2 => .branch (fun r => f (r.getD B.base.initialState)) (liftStmt B q1) (liftStmt B q2)
  | .goto l => .goto (fun r => some (l (r.getD B.base.initialState)))
  | .halt => .halt

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin in
private def zeroGuardMachine (B : Machine) : Machine where
  base := {
    K := B.base.K
    k₀ := B.base.k₀
    k₁ := B.base.k₁
    Γ := B.base.Γ
    Λ := Option B.base.Λ
    main := none
    σ := Option B.base.σ
    initialState := none
    Γk₀Fin := B.base.Γk₀Fin
    m := fun
      | none => .peek B.base.k₀
          (fun _ o => if o.map B.inputAlphabet == some false then none else some B.base.initialState)
          (.branch Option.isNone .halt (.goto (fun _ => some B.base.main)))
      | some l => liftStmt B (B.base.m l) }
  inputAlphabet := B.inputAlphabet
  outputAlphabet := B.outputAlphabet
  queryStack := B.queryStack
  queryAlphabet := B.queryAlphabet
  calls := fun | none => false | some l => B.calls l
  resume := fun | none, _ => .halt | some l, b => liftStmt B (B.resume l b)

private theorem liftStmt_aux (B : Machine) (q : TM2.Stmt B.base.Γ B.base.Λ B.base.σ)
    (r : B.base.σ) (s : ∀ k, List (B.base.Γ k)) :
    TM2.stepAux (liftStmt B q) (some r) s =
      let c := TM2.stepAux q r s
      ⟨c.l.map some, some c.var, c.stk⟩ := by
  induction q generalizing r s with
  | push k f q ih => exact ih r _
  | peek k f q ih => exact ih _ s
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ s
  | branch f q1 q2 ih1 ih2 => dsimp only [liftStmt, TM2.stepAux, Option.getD_some]; cases f r <;> [exact ih2 r s; exact ih1 r s]
  | goto l => rfl
  | halt => rfl

private theorem zeroGuard_false (B : Machine) (hne : B.base.k₀ ≠ B.base.k₁) (O : List Bool → Bool)
    (rest : List Bool) :
    ∃ c, TraceWithin ((zeroGuardMachine B).step O) (zeroGuardMachine B).queryAt
      (initial (zeroGuardMachine B) (false :: rest)) c 1 [] ∧
      c.l = none ∧ (c.stk (zeroGuardMachine B).base.k₁).map (zeroGuardMachine B).outputAlphabet = [] := by
  refine ⟨⟨none, none, (initial B (false :: rest)).stk⟩, ⟨1, le_rfl, ?_⟩, rfl, ?_⟩
  · have hst : (zeroGuardMachine B).step O (initial (zeroGuardMachine B) (false :: rest)) =
        some ⟨none, none, (initial B (false :: rest)).stk⟩ := by
      dsimp only [Machine.step, zeroGuardMachine, FinTM2.step, TM2.step, TM2.stepAux, initial, initList,
        Option.elim_some]
      have hmpr : ∀ {α : Type} {x : α} (e : α = α), Eq.mpr e x = x := fun _ => rfl
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hmpr, List.map_cons, List.head?_cons,
        Option.map_some, Equiv.apply_symm_apply, beq_self_eq_true, Option.isNone_none, Bool.cond_true]
      rfl
    have hq : (zeroGuardMachine B).queryAt (initial (zeroGuardMachine B) (false :: rest)) = none := rfl
    have htr : Trace ((zeroGuardMachine B).step O) (zeroGuardMachine B).queryAt
        (initial (zeroGuardMachine B) (false :: rest)) ⟨none, none, (initial B (false :: rest)).stk⟩ 1
        (((zeroGuardMachine B).queryAt (initial (zeroGuardMachine B) (false :: rest))).toList ++ []) :=
      Trace.next hst (Trace.refl _)
    rwa [hq, Option.toList_none, List.append_nil] at htr
  · dsimp only [zeroGuardMachine, initial, initList]
    simp [hne.symm]

private theorem zeroGuard_true (B : Machine) (O : List Bool → Bool) (rest : List Bool)
    {t : Nat} {qs : List (List Bool)} {c : B.base.Cfg}
    (htr : TraceWithin (B.step O) B.queryAt (initial B (true :: rest)) c t qs) :
    ∃ d, TraceWithin ((zeroGuardMachine B).step O) (zeroGuardMachine B).queryAt
      (initial (zeroGuardMachine B) (true :: rest)) d (t + 1) qs ∧
      d.l = c.l.map some ∧ d.stk = c.stk := by
  let liftCfg (a : B.base.Cfg) : (zeroGuardMachine B).base.Cfg := ⟨a.l.map some, some a.var, a.stk⟩
  have hlift : ∀ {k qs'} {a b : B.base.Cfg}, Trace (B.step O) B.queryAt a b k qs' →
      Trace ((zeroGuardMachine B).step O) (zeroGuardMachine B).queryAt (liftCfg a) (liftCfg b) k qs' := by
    intro k qs' a b h; induction h with
    | refl => exact .refl _
    | @next a b c n qs' hs _ ih =>
      rcases a with ⟨la, ra, sa⟩; cases la with
      | none => cases hs
      | some la =>
        have hst : (zeroGuardMachine B).step O (liftCfg ⟨some la, ra, sa⟩) = some (liftCfg b) := by
          dsimp only [Machine.step, zeroGuardMachine, liftCfg, Option.map_some, Option.elim_some] at hs ⊢
          cases hc : B.calls la <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          · dsimp only [FinTM2.step, TM2.step, zeroGuardMachine, liftCfg] at hs ⊢
            rw [← Option.some.inj hs]; exact congrArg some (liftStmt_aux B (B.base.m la) ra sa)
          · rw [liftStmt_aux, ← Option.some.inj hs]
        have hq : (zeroGuardMachine B).queryAt (liftCfg ⟨some la, ra, sa⟩) = B.queryAt ⟨some la, ra, sa⟩ := rfl
        rw [← hq]; exact .next hst ih
  have h0 : (zeroGuardMachine B).step O (initial (zeroGuardMachine B) (true :: rest)) =
      some (liftCfg (initial B (true :: rest))) := by
    dsimp only [Machine.step, zeroGuardMachine, FinTM2.step, TM2.step, TM2.stepAux, initial, initList, liftCfg,
      Option.elim_some]
    have hmpr : ∀ {α : Type} {x : α} (e : α = α), Eq.mpr e x = x := fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hmpr, List.map_cons, List.head?_cons,
      Option.map_some, Equiv.apply_symm_apply, beq_iff_eq, Option.map_some]
    rfl
  have hq0 : (zeroGuardMachine B).queryAt (initial (zeroGuardMachine B) (true :: rest)) = none := rfl
  obtain ⟨n, hn, tr⟩ := htr
  refine ⟨liftCfg c, ⟨n + 1, by omega, ?_⟩, rfl, rfl⟩
  have := Trace.next h0 (hlift tr)
  rwa [hq0, Option.toList_none, List.nil_append] at this

private theorem two_mul_tri' (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  have he : Even (n * (n - 1)) := by
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by simp; ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by simp; ring⟩
  obtain ⟨k, hk⟩ := he; omega

private theorem rowBlock_spec {q : Nat} (i : Fin q) :
    let blk := (List.finRange i.val).flatMap fun j : Fin i.val =>
      ([⟨i, (j, true)⟩, ⟨i, (j, false)⟩] : List (Σ i : Fin q, Fin i.val × Bool))
    blk.length = 2 * i.val ∧
      ∀ (j : Nat) (hj : j < i.val) (b : Bool),
        blk[2 * j + if b then 0 else 1]? = some ⟨i, (⟨j, hj⟩, b)⟩ := by
  intro blk
  have aux : ∀ (m : Nat) (f : Fin m → Σ i : Fin q, Fin i.val × Bool) (g : Fin m → Σ i : Fin q, Fin i.val × Bool),
      ((List.finRange m).flatMap fun j => [f j, g j]).length = 2 * m ∧
      ∀ (j : Nat) (hj : j < m) (b : Bool),
        ((List.finRange m).flatMap fun j => [f j, g j])[2 * j + if b then 0 else 1]? =
          some (if b then f ⟨j, hj⟩ else g ⟨j, hj⟩) := by
    intro m; induction m with
    | zero => intro _ _; exact ⟨rfl, fun _ hj => by omega⟩
    | succ m ih =>
      intro f g
      obtain ⟨hl, hget⟩ := ih (fun j => f j.succ) (fun j => g j.succ)
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      refine ⟨by simp [hl]; omega, fun j hj b => ?_⟩
      cases j with
      | zero => cases b <;> rfl
      | succ j =>
        have h1 : 2 * (j + 1) + (if b then 0 else 1) = (2 * j + if b then 0 else 1) + 2 := by omega
        rw [h1]
        simpa [Function.comp_def] using hget j (Nat.lt_of_succ_lt_succ hj) b
  obtain ⟨hl, hg⟩ := aux i.val (fun j => ⟨i, (j, true)⟩) (fun j => ⟨i, (j, false)⟩)
  exact ⟨hl, fun j hj b => by rw [hg j hj b]; cases b <;> rfl⟩

private theorem allSignLabels_spec (q : Nat) :
    (allSignLabels q).length = q * (q - 1) ∧
    ∀ (i j : Nat) (hi : i < q) (hj : j < i) (b : Bool),
      (allSignLabels q)[i * (i - 1) + 2 * j + if b then 0 else 1]? = some ⟨⟨i, hi⟩, (⟨j, hj⟩, b)⟩ := by
  have aux : ∀ (m : Nat) (h : m ≤ q),
      let pref := ((List.finRange m).flatMap fun i : Fin m =>
        (List.finRange i.val).flatMap fun j : Fin i.val =>
          ([⟨⟨i.val, i.isLt.trans_le h⟩, (j, true)⟩, ⟨⟨i.val, i.isLt.trans_le h⟩, (j, false)⟩] :
            List (Σ i : Fin q, Fin i.val × Bool)))
      pref.length = m * (m - 1) ∧
      ∀ (i j : Nat) (hi : i < m) (hj : j < i) (b : Bool),
        pref[i * (i - 1) + 2 * j + if b then 0 else 1]? =
          some ⟨⟨i, hi.trans_le h⟩, (⟨j, hj⟩, b)⟩ := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, fun _ _ hi => by omega⟩
    | succ m ih =>
      intro h
      obtain ⟨hl, hg⟩ := ih (Nat.le_of_succ_le h)
      obtain ⟨rhl, rhg⟩ := rowBlock_spec (⟨m, h⟩ : Fin q)
      have hsplit : ((List.finRange (m + 1)).flatMap fun i : Fin (m + 1) =>
          (List.finRange i.val).flatMap fun j : Fin i.val =>
            ([⟨⟨i.val, i.isLt.trans_le h⟩, (j, true)⟩, ⟨⟨i.val, i.isLt.trans_le h⟩, (j, false)⟩] :
              List (Σ i : Fin q, Fin i.val × Bool))) =
          ((List.finRange m).flatMap fun i : Fin m =>
            (List.finRange i.val).flatMap fun j : Fin i.val =>
              ([⟨⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le h)⟩, (j, true)⟩,
                ⟨⟨i.val, i.isLt.trans_le (Nat.le_of_succ_le h)⟩, (j, false)⟩] :
                List (Σ i : Fin q, Fin i.val × Bool))) ++
          ((List.finRange m).flatMap fun j : Fin m =>
            ([⟨⟨m, h⟩, (j, true)⟩, ⟨⟨m, h⟩, (j, false)⟩] : List (Σ i : Fin q, Fin i.val × Bool))) := by
        have hfr : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
          apply List.ext_getElem
          · simp
          · intro i hi _
            by_cases hlt : i < m
            · rw [List.getElem_append_left (by simp [hlt])]; simp
            · rw [List.getElem_append_right (by simp; omega)]; simp; ext; simp at hi ⊢; omega
        rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
        rfl
      rw [hsplit]
      have hlen : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with | zero => rfl | succ k => simp [Nat.succ_mul, Nat.mul_succ]; ring
      refine ⟨by rw [List.length_append, hl, rhl, Nat.add_sub_cancel, hlen], fun i j hi hj b => ?_⟩
      by_cases him : i < m
      · have hle : (i + 1) * i ≤ m * (m - 1) := by
          cases m with
          | zero => omega
          | succ k => simp; exact Nat.mul_le_mul (by omega) (by omega)
        have hstep : i * (i - 1) + 2 * i = (i + 1) * i := by
          cases i with | zero => rfl | succ k => simp [Nat.succ_mul, Nat.mul_succ]; ring
        rw [List.getElem?_append_left (by rw [hl]; cases b <;> simp <;> omega)]
        exact hg i j him hj b
      · obtain rfl : i = m := by omega
        rw [List.getElem?_append_right (by rw [hl]; omega), hl]
        have hsub : i * (i - 1) + 2 * j + (if b then 0 else 1) - i * (i - 1) = 2 * j + if b then 0 else 1 := by omega
        rw [hsub]
        exact rhg j hj b
  exact aux q le_rfl

private theorem allSignLabels_getElem_iff (q r : Nat) (hr : r < q * (q - 1)) :
    ∃ (i : Fin q) (j : Fin i.val) (b : Bool),
      i.val * (i.val - 1) + 2 * j.val + (if b then 0 else 1) = r ∧
      (allSignLabels q)[r]? = some ⟨i, (j, b)⟩ := by
  have hsurj : ∀ m r, r < m * (m - 1) →
      ∃ i j : Nat, ∃ b : Bool, i < m ∧ j < i ∧ i * (i - 1) + 2 * j + (if b then 0 else 1) = r := by
    intro m; induction m with
    | zero => intro _ h; simp at h
    | succ m ih =>
      intro r hr
      by_cases hlt : r < m * (m - 1)
      · obtain ⟨i, j, b, hi, hj, he⟩ := ih r hlt
        exact ⟨i, j, b, Nat.lt_succ_of_lt hi, hj, he⟩
      · have hlen : m * (m - 1) + 2 * m = (m + 1) * m := by
          cases m with | zero => rfl | succ k => simp [Nat.succ_mul, Nat.mul_succ]; ring
        let d := r - m * (m - 1)
        refine ⟨m, d / 2, decide (d % 2 = 0), Nat.lt_succ_self m, by simp at hr; omega, ?_⟩
        by_cases hev : d % 2 = 0 <;> simp [hev, d] <;> omega
  obtain ⟨i, j, b, hi, hj, he⟩ := hsurj q r hr
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, b, he, he ▸ (allSignLabels_spec q).2 i j hi hj b⟩

/-- §E.7.1: Polynomial-time adaptive oracle machine (with `Π₂ᴾ` oracle `RelValid`)
making exactly `F.q * (F.q - 1)` queries on `F.encode` and outputting `encodeSigns (greedyDelete F)`. -/
theorem greedyDelete_machine :
    ∃ (M : Machine) (time : Polynomial Nat),
      ∀ F : RawSystem,
        ∃ (qs : List (List Bool)) (c : M.base.Cfg),
          TraceWithin (M.step (characteristic RelValid)) M.queryAt
            (initial M F.encode) c (time.eval F.encode.length) qs ∧
          c.l = none ∧ (c.stk M.base.k₁).map M.outputAlphabet = encodeSigns (greedyDelete F) ∧
          qs.length = F.q * (F.q - 1) := by
  let idW := Writes.input (id : List Bool → List Bool)
  -- `acc` has length `r`; bit `idx < r` is `true` iff deletion of `lbl_idx` succeeded!
  let idxOf (i j : Nat) (isPos : Bool) : Nat := 2 * (i * (i - 1) / 2 + j) + if isPos then 0 else 1
  let signsFromAcc (q : Nat) (acc : List Bool) (extra : Option Nat) : Signs q :=
    { positive := fun i j =>
        let k := idxOf i.val j.val true
        !(acc[k]?.getD false) && decide (extra ≠ some k)
      negative := fun i j =>
        let k := idxOf i.val j.val false
        !(acc[k]?.getD false) && decide (extra ≠ some k) }
  have mkSignsW : ∀ {A : Type} {s : A → List Bool} {q : A → Nat} {acc : A → List Bool},
      Counts s q → Writes s acc → (dropCur : Bool) →
      Writes s (fun a => encodeSigns (signsFromAcc (q a) (acc a) (if dropCur then some (acc a).length else none))) := by
    intro A s q acc hq hacc dropCur
    let q2 := fun a => q a * q a
    have col := Counts.column s q2
    have rq := hq.row q2; have racc := hacc.row q2
    have ci := col.div rq; have cj := col.mod rq
    have htri := (ci.mul (ci.sub (Counts.constant _ 1))).div (Counts.constant _ 2)
    have hbase := (Counts.constant _ 2).mul (htri.add cj)
    have mkSide (isPos : Bool) : Tests (rowInput s q2) (fun z =>
        let ij := finProdFinEquiv.symm z.2
        if h : ij.2.val < ij.1.val then
          (if isPos then (signsFromAcc (q z.1) (acc z.1) (if dropCur then some (acc z.1).length else none)).positive ij.1 ⟨ij.2.val, h⟩
           else (signsFromAcc (q z.1) (acc z.1) (if dropCur then some (acc z.1).length else none)).negative ij.1 ⟨ij.2.val, h⟩)
        else false) := by
      have hk := hbase.add (Counts.constant _ (if isPos then 0 else 1))
      have hnotAcc := (racc.bit hk).not
      have hnotCur : Tests (rowInput s q2) (fun z =>
          decide ((if dropCur then some (acc z.1).length else none) ≠ some (idxOf (z.2.val / q z.1) (z.2.val % q z.1) isPos))) := by
        cases dropCur with
        | false => exact (Tests.fixed _ true).same fun _ => by simp
        | true =>
          exact (hk.equal racc.length).not.same fun z => by
            simp [idxOf, eq_comm]
      refine ((cj.lt ci).and (hnotAcc.and hnotCur)).same fun z => ?_
      dsimp only
      have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / q z.1 := rfl
      have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % q z.1 := rfl
      by_cases hlt : z.2.val % q z.1 < z.2.val / q z.1
      · have hlt' : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ hlt
        cases isPos <;> simp [hlt, signsFromAcc, idxOf]
      · have hlt' : ¬ (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val := h1 ▸ h2 ▸ hlt
        simp [hlt]
    exact encodeSigns_writes hq _ (mkSide true) (mkSide false)
  -- `step` takes `frame F.encode acc` and emits `encodeGraphInstance F (signsFromAcc F.q acc (some acc.length))`.
  have hl := idW.ones
  have hw := (idW.drop (hl.add (Counts.constant id 1))).take hl
  have hacc := (idW.drop (hl.add (Counts.constant id 1))).drop hl
  obtain ⟨step, hstep⟩ := mkFrame hw (mkSignsW hw.ones hacc true)
  -- `prep` takes `F.encode` and emits `unary (F.q * (F.q - 1)) ++ F.encode`.
  have hq0 := idW.ones
  obtain ⟨prep, hprep⟩ := (hq0.mul (hq0.sub (Counts.constant id 1))).unary.append idW
  -- `post` takes `acc` (of length `q * (q - 1)`) and converts to `encodeSigns (signsFromAcc q acc none)`.
  have hlen := idW.length
  let qRec (u : List Bool) :=
    if u.length = 0 then 1
    else (∑ t : Fin (u.length + 1), if t.val * (t.val - 1) ≤ u.length then 1 else 0) - 1
  have hqRec : Counts id qRec := by
    have ct := Counts.column id (fun u : List Bool => u.length + 1)
    have hflt : Counts id (fun u => ∑ t : Fin (u.length + 1), if t.val * (t.val - 1) ≤ u.length then 1 else 0) :=
      ((hlen.add (Counts.constant id 1)).filter (fun u t => decide (t.val * (t.val - 1) ≤ u.length))
        ((ct.mul (ct.sub (Counts.constant _ 1))).le (hlen.row _))).same fun u =>
        Finset.sum_congr rfl fun t _ => by simp only [decide_eq_true_eq]
    have hrawQ := hflt.sub (Counts.constant id 1)
    have hz := hlen.equal (Counts.constant id 0)
    exact ((hz.weight (Counts.constant id 1)).add (hz.not.weight hrawQ)).same fun u => by
      dsimp only [qRec, id]; split_ifs <;> simp_all
  obtain ⟨post, hpost⟩ := mkSignsW hqRec idW false
  let coreM := PostCompose.machine (BitQuerySubstitution.front prep (OracleFold.machine step)) post
  let M := zeroGuardMachine coreM
  let nPoly : Polynomial Nat := X * X
  let midLen : Polynomial Nat := nPoly + 1 + X
  let rLen : Polynomial Nat := C 2 * X + 1 + nPoly
  let foldTime : Polynomial Nat :=
    nPoly * (C 3 * X + C 2 * nPoly + step.clock.comp rLen + step.queryClock.comp rLen + C 8) + C 2 * nPoly + C 3
  let preTime : Polynomial Nat := prep.clock + foldTime + C 2 * midLen + C 4
  let time : Polynomial Nat := preTime + post.clock.comp nPoly + C 2 * nPoly + C 3
  refine ⟨M, time, fun F => ?_⟩
  have hne : coreM.base.k₀ ≠ coreM.base.k₁ := fun e => by cases e
  by_cases hqCase : F.q = 0
  · have henc : F.encode = false :: (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i))) := by
      simp [RawSystem.encode, hqCase, unary]
    obtain ⟨c, htr, hh, ho⟩ := zeroGuard_false coreM hne (characteristic RelValid) _
    rw [← henc] at htr
    obtain ⟨n', hn', tr'⟩ := htr
    refine ⟨[], c, ⟨n', hn'.trans (by simp [time]), tr'⟩, hh, ?_, by simp [hqCase]⟩
    rw [ho]; symm; unfold encodeSigns encodeSign encodeTable; simp [hqCase]
  · obtain ⟨q', hqCase⟩ := Nat.exists_eq_succ_of_ne_zero hqCase
    have henc : F.encode = true :: (List.replicate q' true ++ false ::
        (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i)))) := by
      simp [RawSystem.encode, hqCase, unary, List.replicate_succ]
    let w := F.encode
    let N := F.q * (F.q - 1)
    let O := characteristic RelValid
    have hqW : (indexOnes.apply false w).length = F.q := by
      simp [w, RawSystem.encode, List.append_assoc, first_ones]
    have hprepW : prep.generate w = unary N ++ w := by
      have := hprep w; simpa [hqW, N] using this
    obtain ⟨c0, htr0, hh0, ho0⟩ := OracleFold.traced_run step O N w
    obtain ⟨c1, htr1, hh1, ho1⟩ := precompose_traced prep (OracleFold.machine step) hprepW htr0 hh0 ho0
    obtain ⟨c2, htr2, hh2, ho2⟩ := postCompose_traced (BitQuerySubstitution.front prep (OracleFold.machine step)) post htr1 hh1 ho1
    dsimp only [w] at htr2; rw [henc] at htr2
    obtain ⟨c3, htr3, hh3, hs3⟩ := zeroGuard_true coreM O _ htr2
    rw [← henc] at htr3
    -- Show `idxOf` matches `i * (i - 1) + 2 * j + if b then 0 else 1` and is injective on valid labels.
    have hidxEq (i j : Nat) (b : Bool) : idxOf i j b = i * (i - 1) + 2 * j + if b then 0 else 1 := by
      dsimp [idxOf]; have := two_mul_tri' i; omega
    have hidxInj {i1 j1 i2 j2 : Nat} {b1 b2 : Bool} (h1 : j1 < i1) (h2 : j2 < i2)
        (he : idxOf i1 j1 b1 = idxOf i2 j2 b2) : i1 = i2 ∧ j1 = j2 ∧ b1 = b2 := by
      rw [hidxEq, hidxEq] at he
      have hev (a : Nat) : (a * (a - 1)) % 2 = 0 := by have := two_mul_tri' a; omega
      have hbi : b1 = b2 := by
        have h1 := hev i1; have h2 := hev i2
        cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] at he <;> first | rfl | omega
      subst hbi
      have h12 : i1 = i2 := by
        by_contra hne
        have hstep (a : Nat) : a * (a - 1) + 2 * a = (a + 1) * a := by
          cases a with | zero => rfl | succ k => simp [Nat.succ_mul, Nat.mul_succ]; ring
        have hlt_le {a b : Nat} (hab : a < b) : (a + 1) * a ≤ b * (b - 1) := by
          cases b with | zero => omega | succ k => simp; exact Nat.mul_le_mul (by omega) (by omega)
        rcases lt_or_gt_of_ne hne with h | h
        · have := hstep i1; have := hlt_le h; omega
        · have := hstep i2; have := hlt_le h; omega
      subst h12; exact ⟨rfl, by omega, rfl⟩
    have hallLen : (allSignLabels F.q).length = N := (allSignLabels_spec F.q).1
    have signs_ext {A B : Signs F.q} (hp : ∀ i j, A.positive i j = B.positive i j)
        (hn : ∀ i j, A.negative i j = B.negative i j) : A = B := by
      cases A; cases B; congr 1 <;> funext i j <;> [exact hp i j; exact hn i j]
    have hinv : ∀ r ≤ N,
        greedyDeleteLoop F ((allSignLabels F.q).drop r)
          (signsFromAcc F.q (OracleFold.seq step.generate O w r) none) = greedyDelete F := by
      intro r hr; induction r with
      | zero =>
        simp only [List.drop_zero, OracleFold.seq, greedyDelete]
        exact congrArg (greedyDeleteLoop F (allSignLabels F.q))
          (signs_ext (fun _ _ => by simp [signsFromAcc, fullSigns]) (fun _ _ => by simp [signsFromAcc, fullSigns]))
      | succ r ih =>
        obtain ⟨i0, j0, b0, hidx0, hget0⟩ := allSignLabels_getElem_iff F.q r (by omega)
        have hdrop : (allSignLabels F.q).drop r = ⟨i0, (j0, b0)⟩ :: (allSignLabels F.q).drop (r + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [hallLen]; omega)]
          have : (allSignLabels F.q)[r]'(by rw [hallLen]; omega) = ⟨i0, (j0, b0)⟩ := by
            rw [List.getElem?_eq_getElem (by rw [hallLen]; omega)] at hget0
            exact Option.some.inj hget0
          rw [this]
        have hidx0' : idxOf i0.val j0.val b0 = r := by rw [hidxEq]; exact hidx0
        let acc := OracleFold.seq step.generate O w r
        have haccLen : acc.length = r := OracleFold.seq_length _ _ _ _
        have herase : eraseSign (signsFromAcc F.q acc none) i0 j0 b0 = signsFromAcc F.q acc (some r) := by
          cases b0 <;> (apply signs_ext <;> intro i j <;> simp only [eraseSign, signsFromAcc])
          · by_cases hi : i.val = i0.val ∧ j.val = j0.val
            · have hne : idxOf i.val j.val true ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); cases this.2.2
              simp [hne.symm]
            · have hne : idxOf i.val j.val true ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); exact hi ⟨this.1, this.2.1⟩
              simp [hne.symm]
          · by_cases hi : i.val = i0.val ∧ j.val = j0.val
            · have h1 : i = i0 := Fin.ext hi.1; subst h1
              have h2 : j = j0 := Fin.ext hi.2; subst h2
              simp [hidx0']
            · have hne : idxOf i.val j.val false ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); exact hi ⟨this.1, this.2.1⟩
              have hni : ¬ (i.val = i0.val ∧ j.val = j0.val) := hi
              by_cases h1 : i.val = i0.val
              · obtain rfl : i = i0 := Fin.ext h1
                simp [show j.val ≠ j0.val from fun h2 => hni ⟨rfl, h2⟩, hne.symm]
              · simp [h1, hne.symm]
          · by_cases hi : i.val = i0.val ∧ j.val = j0.val
            · have h1 : i = i0 := Fin.ext hi.1; subst h1
              have h2 : j = j0 := Fin.ext hi.2; subst h2
              simp [hidx0']
            · have hne : idxOf i.val j.val true ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); exact hi ⟨this.1, this.2.1⟩
              have hni : ¬ (i.val = i0.val ∧ j.val = j0.val) := hi
              by_cases h1 : i.val = i0.val
              · obtain rfl : i = i0 := Fin.ext h1
                simp [show j.val ≠ j0.val from fun h2 => hni ⟨rfl, h2⟩, hne.symm]
              · simp [h1, hne.symm]
          · by_cases hi : i.val = i0.val ∧ j.val = j0.val
            · have hne : idxOf i.val j.val false ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); cases this.2.2
              simp [hne.symm]
            · have hne : idxOf i.val j.val false ≠ r := fun he => by
                have := hidxInj j.isLt j0.isLt (he.trans hidx0'.symm); exact hi ⟨this.1, this.2.1⟩
              simp [hne.symm]
        have hqStep : step.generate (frame w acc) = encodeGraphInstance F (signsFromAcc F.q acc (some r)) := by
          have hs : step.generate (frame w acc) =
              frame (((frame w acc).drop ((indexOnes.apply false (frame w acc)).length + 1)).take (indexOnes.apply false (frame w acc)).length)
                (encodeSigns (signsFromAcc (indexOnes.apply false (((frame w acc).drop ((indexOnes.apply false (frame w acc)).length + 1)).take (indexOnes.apply false (frame w acc)).length)).length
                  (((frame w acc).drop ((indexOnes.apply false (frame w acc)).length + 1)).drop (indexOnes.apply false (frame w acc)).length)
                  (some (((frame w acc).drop ((indexOnes.apply false (frame w acc)).length + 1)).drop (indexOnes.apply false (frame w acc)).length).length))) :=
            hstep (frame w acc)
          have hfr1 := readUnary_some_vals (readUnary_encode w.length (w ++ acc))
          have hwE : frame w acc = unary w.length ++ (w ++ acc) := by simp [frame, List.append_assoc]
          have hlen1 : (indexOnes.apply false (frame w acc)).length = w.length := by rw [hwE, hfr1.1]
          have hdrop1 : (frame w acc).drop (w.length + 1) = w ++ acc := by rw [hwE, hfr1.2]
          rw [hlen1, hdrop1, List.take_left, List.drop_left, hqW, haccLen] at hs
          exact hs
        have hstepNext : signsFromAcc F.q (acc ++ [O (step.generate (frame w acc))]) none =
            if @decide (RelativeValid (eraseSign (signsFromAcc F.q acc none) i0 j0 b0).graph F.system)
                (Classical.propDecidable _) then
              eraseSign (signsFromAcc F.q acc none) i0 j0 b0
            else signsFromAcc F.q acc none := by
          have hO : O (step.generate (frame w acc)) =
              @decide (RelativeValid (signsFromAcc F.q acc (some r)).graph F.system) (Classical.propDecidable _) := by
            rw [hqStep]; apply Bool.eq_iff_iff.mpr
            simp only [O, characteristic]
            rw [@decide_eq_true_eq _ (Classical.propDecidable _), @decide_eq_true_eq _ (Classical.propDecidable _)]
            simp only [RelValid, decodeGraphInstance_encode, Option.some.injEq, exists_eq_left']
          rw [hO, herase]
          cases hrv : @decide (RelativeValid (signsFromAcc F.q acc (some r)).graph F.system) (Classical.propDecidable _) with
          | true =>
            simp only [↓reduceIte]
            apply signs_ext <;> intro i j <;> simp only [signsFromAcc, ne_eq, Option.some.injEq]
            · by_cases hk : idxOf i.val j.val true < r
              · rw [List.getElem?_append_left (by omega)]
                simp [show r ≠ idxOf i.val j.val true by omega]
              · by_cases hke : idxOf i.val j.val true = r
                · rw [hke, List.getElem?_append_right (by omega)]; simp [haccLen]
                · rw [List.getElem?_eq_none (by simp [haccLen]; omega), List.getElem?_eq_none (by omega)]
                  simp [show r ≠ idxOf i.val j.val true by omega]
            · by_cases hk : idxOf i.val j.val false < r
              · rw [List.getElem?_append_left (by omega)]
                simp [show r ≠ idxOf i.val j.val false by omega]
              · by_cases hke : idxOf i.val j.val false = r
                · rw [hke, List.getElem?_append_right (by omega)]; simp [haccLen]
                · rw [List.getElem?_eq_none (by simp [haccLen]; omega), List.getElem?_eq_none (by omega)]
                  simp [show r ≠ idxOf i.val j.val false by omega]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply signs_ext <;> intro i j <;> simp only [signsFromAcc]
            · by_cases hk : idxOf i.val j.val true < r
              · rw [List.getElem?_append_left (by omega)]
              · by_cases hke : idxOf i.val j.val true = r
                · rw [hke, List.getElem?_append_right (by omega), show acc[r]? = none from List.getElem?_eq_none (by omega)]
                  simp [haccLen]
                · rw [List.getElem?_eq_none (by simp [haccLen]; omega), List.getElem?_eq_none (by omega)]
            · by_cases hk : idxOf i.val j.val false < r
              · rw [List.getElem?_append_left (by omega)]
              · by_cases hke : idxOf i.val j.val false = r
                · rw [hke, List.getElem?_append_right (by omega), show acc[r]? = none from List.getElem?_eq_none (by omega)]
                  simp [haccLen]
                · rw [List.getElem?_eq_none (by simp [haccLen]; omega), List.getElem?_eq_none (by omega)]
        rw [← ih (by omega), hdrop, greedyDeleteLoop]
        dsimp only [OracleFold.seq]
        change greedyDeleteLoop F ((allSignLabels F.q).drop (r + 1))
            (signsFromAcc F.q (acc ++ [O (step.generate (frame w acc))]) none) = _
        rw [hstepNext]
        dsimp only [acc]
        by_cases hP : RelativeValid (eraseSign (signsFromAcc F.q (OracleFold.seq step.generate O w r) none) i0 j0 b0).graph F.system
        · simp only [hP, decide_true, ↓reduceIte]
        · simp only [hP, decide_false, Bool.false_eq_true, ↓reduceIte]
    have haccFin := hinv N le_rfl
    rw [List.drop_eq_nil_of_le (by rw [hallLen]), greedyDeleteLoop] at haccFin
    have hqRecEq : qRec (OracleFold.seq step.generate O w N) = F.q := by
      have hlN : (OracleFold.seq step.generate O w N).length = N := OracleFold.seq_length _ _ _ _
      dsimp only [qRec]; rw [hlN]
      cases q' with
      | zero => simp [N, hqCase]
      | succ q'' =>
        have hNpos : N ≠ 0 := by simp [N, hqCase]
        simp only [hNpos, ↓reduceIte]
        have hNle : F.q + 1 ≤ N + 1 := by simp [N, hqCase]
        have hiff (t : Nat) : t * (t - 1) ≤ N ↔ t < F.q + 1 := by
          dsimp only [N]
          constructor
          · intro h; by_contra hge
            have hge' : F.q + 1 ≤ t := by omega
            have h1 : (F.q + 1) * F.q ≤ t * (t - 1) := by
              cases t with | zero => omega | succ k => simp; exact Nat.mul_le_mul (by omega) (by omega)
            have : F.q * (F.q - 1) < (F.q + 1) * F.q := by simp [hqCase]; nlinarith
            omega
          · intro h; exact Nat.mul_le_mul (by omega) (by omega)
        have hsum : (∑ t : Fin (N + 1), if t.val * (t.val - 1) ≤ N then 1 else 0) = F.q + 1 := by
          have aux : ∀ m k, k ≤ m → (∑ t : Fin m, if t.val < k then 1 else 0) = k := by
            intro m; induction m with
            | zero => intro k hk; simp; omega
            | succ m ihm =>
              intro k hk; rw [Fin.sum_univ_castSucc]
              by_cases hkm : k ≤ m
              · simp [ihm k hkm, show ¬ m < k by omega]
              · obtain rfl : k = m + 1 := by omega
                have : (∑ x : Fin m, if (x.castSucc : Fin (m + 1)).val < m + 1 then 1 else 0) =
                    ∑ x : Fin m, if x.val < m then 1 else 0 :=
                  Finset.sum_congr rfl fun x _ => by simp [x.isLt, show x.val < m + 1 by omega]
                rw [this, ihm m le_rfl]; simp
          rw [show (fun t : Fin (N + 1) => if t.val * (t.val - 1) ≤ N then 1 else 0) =
              (fun t : Fin (N + 1) => if t.val < F.q + 1 then 1 else 0) from funext fun t => by simp [hiff]]
          exact aux (N + 1) (F.q + 1) hNle
        rw [hsum]; omega
    have hpostOut : post.generate (OracleFold.seq step.generate O w N) = encodeSigns (greedyDelete F) := by
      have hp : post.generate (OracleFold.seq step.generate O w N) =
          encodeSigns (signsFromAcc (qRec (OracleFold.seq step.generate O w N)) (OracleFold.seq step.generate O w N) none) :=
        hpost (OracleFold.seq step.generate O w N)
      rw [hp, hqRecEq, haccFin]
    have hqLe : F.q ≤ w.length := rawSystem_q_le_len F
    have hNLe : N ≤ nPoly.eval w.length := by
      simp [N, nPoly]; exact Nat.mul_le_mul hqLe ((Nat.sub_le _ _).trans hqLe)
    obtain ⟨n', hn', tr'⟩ := htr3
    refine ⟨OracleFold.queries step.generate O w N, c3, ⟨n', hn'.trans ?_, tr'⟩,
      by rw [hh3, hh2]; rfl, by dsimp only [M, zeroGuardMachine]; rw [hs3]; dsimp only [coreM]; exact ho2.trans hpostOut,
      OracleFold.queries_length _ _ _ _⟩
    have hlN : (OracleFold.seq step.generate O w N).length = N := OracleFold.seq_length _ _ _ _
    have hrl : 2 * w.length + 1 + N ≤ rLen.eval w.length := by simp [rLen]; omega
    have hcl : step.clock.eval (2 * w.length + 1 + N) ≤ step.clock.eval (rLen.eval w.length) :=
      nat_polynomial_eval_monotone step.clock hrl
    have hql : step.queryClock.eval (2 * w.length + 1 + N) ≤ step.queryClock.eval (rLen.eval w.length) :=
      nat_polynomial_eval_monotone step.queryClock hrl
    have hpc : post.clock.eval (OracleFold.seq step.generate O w N).length ≤ post.clock.eval (nPoly.eval w.length) :=
      nat_polynomial_eval_monotone post.clock (by rw [hlN]; exact hNLe)
    have hrt : OracleFold.roundTime step N w.length ≤
        (C 3 * X + C 2 * nPoly + step.clock.comp rLen + step.queryClock.comp rLen + C 8).eval w.length := by
      simp only [OracleFold.roundTime, eval_add, eval_mul, eval_C, eval_X, eval_comp] at *; omega
    have hmul : N * OracleFold.roundTime step N w.length ≤
        nPoly.eval w.length * (C 3 * X + C 2 * nPoly + step.clock.comp rLen + step.queryClock.comp rLen + C 8).eval w.length :=
      Nat.mul_le_mul hNLe hrt
    dsimp only [w] at hmul hpc hNLe hlN
    simp only [time, preTime, foldTime, midLen, List.length_append, unary_length, hlN,
      eval_add, eval_mul, eval_C, eval_X, eval_one, eval_comp] at hmul hpc hNLe hn' ⊢
    omega

/-! ### 4. §E.7.2: Syntactic polarity, witness transformers, and collapse -/

theorem formulaPolarity_mono {m : Nat} (neg : Bool) (p : UnboundedFormula (Fin m))
    (j : Fin m) (u v : Transcript m) (hsame : ∀ k : Fin m, k ≠ j → u k = v k) :
    ((formulaPolarity neg p j).1 = false → (Bool.xor neg (p.eval u) = true → u j = true → v j = false → Bool.xor neg (p.eval v) = true)) ∧
    ((formulaPolarity neg p j).2 = false → (Bool.xor neg (p.eval u) = true → u j = false → v j = true → Bool.xor neg (p.eval v) = true)) := by
  induction p generalizing neg with
  | literal b =>
    constructor <;> intro _ hu _ _ <;> simpa using hu
  | input i =>
    by_cases hij : i = j
    · subst hij
      cases neg <;> simp [formulaPolarity]
    · simp only [formulaPolarity, hij, ↓reduceIte, UnboundedFormula.eval_input, hsame i hij]
      exact ⟨fun _ h _ _ => h, fun _ h _ _ => h⟩
  | neg p ih =>
    have h := ih (!neg)
    constructor <;> intro hp hu huj hvj
    · have hu' : Bool.xor (!neg) (p.eval u) = true := by
        simp only [UnboundedFormula.eval_neg] at hu
        cases neg <;> cases hpu : p.eval u <;> simp [hpu] at hu ⊢
      have hv' := h.1 hp hu' huj hvj
      simp only [UnboundedFormula.eval_neg]
      cases neg <;> cases hpv : p.eval v <;> simp [hpv] at hv' ⊢
    · have hu' : Bool.xor (!neg) (p.eval u) = true := by
        simp only [UnboundedFormula.eval_neg] at hu
        cases neg <;> cases hpu : p.eval u <;> simp [hpu] at hu ⊢
      have hv' := h.2 hp hu' huj hvj
      simp only [UnboundedFormula.eval_neg]
      cases neg <;> cases hpv : p.eval v <;> simp [hpv] at hv' ⊢
  | @all k args ih =>
    constructor <;> intro hp hu huj hvj
    · simp only [formulaPolarity, List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true] at hp
      cases neg with
      | false =>
        simp only [Bool.false_xor, UnboundedFormula.eval_all] at hu ⊢
        intro r; exact (Bool.false_xor _).symm.trans ((ih r false).1 (hp r) (by simpa using hu r) huj hvj)
      | true =>
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, Ne, UnboundedFormula.eval_all, not_forall] at hu ⊢
        obtain ⟨r, hr⟩ := hu
        refine ⟨r, fun hrv => ?_⟩
        have hv' := (ih r true).1 (hp r) (by simp [Bool.eq_false_iff.mpr hr]) huj hvj
        simp [hrv] at hv'
    · simp only [formulaPolarity, List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true] at hp
      cases neg with
      | false =>
        simp only [Bool.false_xor, UnboundedFormula.eval_all] at hu ⊢
        intro r; exact (Bool.false_xor _).symm.trans ((ih r false).2 (hp r) (by simpa using hu r) huj hvj)
      | true =>
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, Ne, UnboundedFormula.eval_all, not_forall] at hu ⊢
        obtain ⟨r, hr⟩ := hu
        refine ⟨r, fun hrv => ?_⟩
        have hv' := (ih r true).2 (hp r) (by simp [Bool.eq_false_iff.mpr hr]) huj hvj
        simp [hrv] at hv'
  | @any k args ih =>
    constructor <;> intro hp hu huj hvj
    · simp only [formulaPolarity, List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true] at hp
      cases neg with
      | false =>
        simp only [Bool.false_xor, UnboundedFormula.eval_any] at hu ⊢
        obtain ⟨r, hr⟩ := hu; exact ⟨r, (Bool.false_xor _).symm.trans ((ih r false).1 (hp r) (by simpa using hr) huj hvj)⟩
      | true =>
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, Ne, UnboundedFormula.eval_any, not_exists] at hu ⊢
        intro r hrv
        have hv' := (ih r true).1 (hp r) (by simp [Bool.eq_false_iff.mpr (hu r)]) huj hvj
        simp [hrv] at hv'
    · simp only [formulaPolarity, List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true] at hp
      cases neg with
      | false =>
        simp only [Bool.false_xor, UnboundedFormula.eval_any] at hu ⊢
        obtain ⟨r, hr⟩ := hu; exact ⟨r, (Bool.false_xor _).symm.trans ((ih r false).2 (hp r) (by simpa using hr) huj hvj)⟩
      | true =>
        simp only [Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff, Ne, UnboundedFormula.eval_any, not_exists] at hu ⊢
        intro r hrv
        have hv' := (ih r true).2 (hp r) (by simp [Bool.eq_false_iff.mpr (hu r)]) huj hvj
        simp [hrv] at hv'

theorem formulaPolarity_localLE {m : Nat} (p : UnboundedFormula (Fin m)) (u v : Transcript m)
    (hle : ∀ j : Fin m,
      ((formulaPolarity false p j).1 = true → u j = true → v j = true) ∧
      ((formulaPolarity false p j).2 = true → v j = true → u j = true))
    (hu : p.eval u = true) : p.eval v = true := by
  suffices aux : ∀ d (u v : Transcript m),
      (∑ j : Fin m, if u j = v j then 0 else 1) = d →
      (∀ j : Fin m,
        ((formulaPolarity false p j).1 = true → u j = true → v j = true) ∧
        ((formulaPolarity false p j).2 = true → v j = true → u j = true)) →
      p.eval u = true → p.eval v = true from aux _ u v rfl hle hu
  intro d; induction d with
  | zero =>
    intro u v hd _ hu
    have heq : u = v := funext fun j => by
      have := (Finset.sum_eq_zero_iff.mp hd) j (Finset.mem_univ j)
      by_contra hne; simp [hne] at this
    rwa [← heq]
  | succ d ih =>
    intro u v hd hle hu
    have hex : ∃ j : Fin m, u j ≠ v j := by
      by_contra hall; push Not at hall
      have : (∑ j : Fin m, if u j = v j then 0 else 1) = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
      omega
    obtain ⟨j, hj⟩ := hex
    let u' : Transcript m := fun k => if k = j then v j else u k
    have hu' : p.eval u' = true := by
      have hm := formulaPolarity_mono false p j u u' (fun k hk => by simp [u', hk])
      cases huj : u j <;> cases hvj : v j
      · exact (hj (huj.trans hvj.symm)).elim
      · have hnf : (formulaPolarity false p j).2 = false := by
          by_contra ht; have := (hle j).2 (Bool.eq_true_of_not_eq_false ht) hvj; rw [huj] at this; cases this
        simpa [hu] using hm.2 hnf (by simpa using hu) huj (by simp [u', hvj])
      · have hpf : (formulaPolarity false p j).1 = false := by
          by_contra ht; have := (hle j).1 (Bool.eq_true_of_not_eq_false ht) huj; rw [hvj] at this; cases this
        simpa [hu] using hm.1 hpf (by simpa using hu) huj (by simp [u', hvj])
      · exact (hj (huj.trans hvj.symm)).elim
    refine ih u' v ?_ (fun k => by
      by_cases hk : k = j
      · subst hk; simp [u']
      · simpa [u', hk] using hle k) hu'
    have hdiff : (∑ k : Fin m, if u k = v k then 0 else 1) =
        (∑ k : Fin m, if u' k = v k then 0 else 1) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hrest : (∑ k ∈ Finset.univ.erase j, if u k = v k then 0 else 1) =
          ∑ k ∈ Finset.univ.erase j, if u' k = v k then 0 else 1 :=
        Finset.sum_congr rfl fun k hk => by simp [u', Finset.ne_of_mem_erase hk]
      rw [hrest]; simp [u', hj]; omega
    omega

theorem syntacticSigns_respects (F : RawSystem) : Respects (syntacticSigns F).graph F.system := by
  have hcirc : ∀ {n : Nat} (C : BooleanCircuit n) (k : Nat) (hk : k ≤ C.gateCount)
      (u v : Transcript n) (j : Fin n),
      (∀ s : Fin n, s ≠ j → u s = v s) →
      ∀ w : Fin (n + k),
        ((circuitPrefixPolarity C k hk w j).1 = false → C.values u k hk w = true → u j = true → v j = false → C.values v k hk w = true) ∧
        ((circuitPrefixPolarity C k hk w j).2 = false → C.values u k hk w = true → u j = false → v j = true → C.values v k hk w = true) := by
    intro n C k; induction k with
    | zero =>
      intro hk u v j hsame w
      have hu : C.values u 0 hk w = u ⟨w.val, w.isLt⟩ := rfl
      have hv : C.values v 0 hk w = v ⟨w.val, w.isLt⟩ := rfl
      rw [hu, hv]
      by_cases hw : (⟨w.val, w.isLt⟩ : Fin n) = j
      · subst hw; simp [circuitPrefixPolarity]
      · simp only [circuitPrefixPolarity, hsame _ hw]
        exact ⟨fun _ h _ _ => h, fun _ h _ _ => h⟩
    | succ k ih =>
      intro hk u v j hsame w
      let hk' := Nat.le_of_succ_le hk
      have hprev := ih hk' u v j hsame
      by_cases hw : w.val < n + k
      · have hpu : C.values u (k + 1) hk w = C.values u k hk' ⟨w.val, hw⟩ := by
          simp [BooleanCircuit.values, Fin.snoc, Fin.castLT, hw]
        have hpv : C.values v (k + 1) hk w = C.values v k hk' ⟨w.val, hw⟩ := by
          simp [BooleanCircuit.values, Fin.snoc, Fin.castLT, hw]
        rw [hpu, hpv]
        simpa [circuitPrefixPolarity, hw] using hprev ⟨w.val, hw⟩
      · have hwe : w = Fin.last (n + k) := Fin.ext (by have := w.isLt; simp; omega)
        subst hwe
        have hpu : C.values u (k + 1) hk (Fin.last (n + k)) = (C.gate ⟨k, hk⟩).eval (C.values u k hk') := by
          simp [BooleanCircuit.values]
        have hpv : C.values v (k + 1) hk (Fin.last (n + k)) = (C.gate ⟨k, hk⟩).eval (C.values v k hk') := by
          simp [BooleanCircuit.values]
        rw [hpu, hpv]
        constructor
        · intro hp hu huj hvj
          simp only [circuitPrefixPolarity, show ¬ (Fin.last (n + k)).val < n + k by simp, ↓reduceDIte,
            List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff] at hp
          refine formulaPolarity_localLE (C.gate ⟨k, hk⟩) _ _ (fun a => ?_) hu
          have ha := hp a
          refine ⟨fun hgp hau => ?_, fun hgn hav => ?_⟩
          · have hup : (circuitPrefixPolarity C k hk' a j).1 = false := by
              cases h1 : (circuitPrefixPolarity C k hk' a j).1 <;> simp_all
            exact (hprev a).1 hup hau huj hvj
          · have hun : (circuitPrefixPolarity C k hk' a j).2 = false := by
              cases h1 : (circuitPrefixPolarity C k hk' a j).2 <;> simp_all
            cases hau : C.values u k hk' a
            · have := (ih hk' v u j (fun s hs => (hsame s hs).symm) a).2 hun hav hvj huj
              rw [hau] at this; cases this
            · rfl
        · intro hn hu huj hvj
          simp only [circuitPrefixPolarity, show ¬ (Fin.last (n + k)).val < n + k by simp, ↓reduceDIte,
            List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true, Bool.or_eq_false_iff,
            Bool.and_eq_false_iff] at hn
          refine formulaPolarity_localLE (C.gate ⟨k, hk⟩) _ _ (fun a => ?_) hu
          have ha := hn a
          refine ⟨fun hgp hau => ?_, fun hgn hav => ?_⟩
          · have hun : (circuitPrefixPolarity C k hk' a j).2 = false := by
              cases h1 : (circuitPrefixPolarity C k hk' a j).2 <;> simp_all
            exact (hprev a).2 hun hau huj hvj
          · have hup : (circuitPrefixPolarity C k hk' a j).1 = false := by
              cases h1 : (circuitPrefixPolarity C k hk' a j).1 <;> simp_all
            cases hau : C.values u k hk' a
            · have := (ih hk' v u j (fun s hs => (hsame s hs).symm) a).1 hup hav hvj huj
              rw [hau] at this; cases this
            · rfl
  rw [respects_iff_hasSigns]
  constructor
  · rintro i j ⟨p, h0, ⟨w, hw⟩⟩
    by_contra hp; apply h0; refine ⟨w, ?_⟩
    have := (hcirc (F.verify i) _ le_rfl (Fin.append (updateHistory p j true) w)
      (Fin.append (updateHistory p j false) w) (j.castAdd F.witnessBits)
      (fun s hs => by
        by_cases h : s.val < i.val
        · have hs' : s = (⟨s.val, h⟩ : Fin i.val).castAdd F.witnessBits := Fin.ext rfl
          have hne : (⟨s.val, h⟩ : Fin i.val) ≠ j := fun e => hs (Fin.ext (by simpa using congrArg Fin.val e))
          rw [hs', Fin.append_left, Fin.append_left, updateHistory_ne _ hne, updateHistory_ne _ hne]
        · simp [Fin.append, Fin.addCases, h]) (F.verify i).output).1 (Bool.eq_false_iff.mpr hp) hw
      (by simp [Fin.append_left, updateHistory_self]) (by simp [Fin.append_left, updateHistory_self])
    exact this
  · rintro i j ⟨p, ⟨w, hw⟩, h0⟩
    by_contra hn; apply h0; refine ⟨w, ?_⟩
    have := (hcirc (F.verify i) _ le_rfl (Fin.append (updateHistory p j false) w)
      (Fin.append (updateHistory p j true) w) (j.castAdd F.witnessBits)
      (fun s hs => by
        by_cases h : s.val < i.val
        · have hs' : s = (⟨s.val, h⟩ : Fin i.val).castAdd F.witnessBits := Fin.ext rfl
          have hne : (⟨s.val, h⟩ : Fin i.val) ≠ j := fun e => hs (Fin.ext (by simpa using congrArg Fin.val e))
          rw [hs', Fin.append_left, Fin.append_left, updateHistory_ne _ hne, updateHistory_ne _ hne]
        · simp [Fin.append, Fin.addCases, h]) (F.verify i).output).2 (Bool.eq_false_iff.mpr hn) hw
      (by simp [Fin.append_left, updateHistory_self]) (by simp [Fin.append_left, updateHistory_self])
    exact this

-- Wait: note `syntacticGraphBits_computes` + `syntactic_parity_example` + `witnessTransformer_not_in_np` + `short_relValid_cert_collapse` follow below!

private def packPol (m : Nat) (rem acc stk : List Bool) : List Bool :=
  unary m ++ unary rem.length ++ rem ++ acc ++ stk

private def formulaPolStep (st : List Bool) : List Bool :=
  let m := (indexOnes.apply false st).length
  let r0 := st.drop (m + 1)
  let rl := (indexOnes.apply false r0).length
  let r1 := r0.drop (rl + 1)
  let rem := r1.take rl
  let acc := (r1.drop rl).take (2 * m)
  let stk := (r1.drop rl).drop (2 * m)
  let raw :=
    if (readUnary st).isSome && (readUnary r0).isSome &&
       decide (rl + 2 * m ≤ r1.length) && decide (0 < stk.length) && decide (3 ≤ rl) then
      let par := stk[0]?.getD false
      let stk' := stk.drop 1
      let b0 := rem[0]?.getD false
      let b1 := rem[1]?.getD false
      let b2 := rem[2]?.getD false
      let after3 := rem.drop 3
      if !b0 && !b1 then
        packPol m after3 acc stk'
      else if !b0 && b1 && !b2 then
        if (readUnary after3).isSome then
          let iv := (indexOnes.apply false after3).length
          let rem' := after3.drop (iv + 1)
          let pos := 2 * iv + if par then 1 else 0
          let acc' := List.ofFn fun t : Fin acc.length =>
            acc[t.val]?.getD false || decide (t.val = pos)
          packPol m rem' acc' stk'
        else st
      else if !b0 && b1 && b2 then
        packPol m after3 acc ((!par) :: stk')
      else if b0 && !b1 then
        if (readUnary after3).isSome then
          let kv := (indexOnes.apply false after3).length
          let rem' := after3.drop (kv + 1)
          packPol m rem' acc (List.replicate kv par ++ stk')
        else st
      else st
    else st
  if raw.length ≤ st.length then raw else st

private theorem formulaPolStep_len (st : List Bool) : (formulaPolStep st).length ≤ st.length := by
  dsimp only [formulaPolStep]; split_ifs <;> omega

private theorem formulaPolStep_computes : Computes formulaPolStep := by
  let idW := Writes.input (id : List Bool → List Bool)
  have hm := idW.ones
  have hr0 := idW.drop (hm.add (Counts.constant id 1))
  have hrl := hr0.ones
  have hr1 := hr0.drop (hrl.add (Counts.constant id 1))
  have hrem := hr1.take hrl
  have h2m := (Counts.constant id 2).mul hm
  have hacc := (hr1.drop hrl).take h2m
  have hstk := (hr1.drop hrl).drop h2m
  have hok := (hasUnary_tests idW).and ((hasUnary_tests hr0).and
    (((hrl.add h2m).le hr1.length).and
      (((Counts.constant id 0).lt hstk.length).and ((Counts.constant id 3).le hrl))))
  have hpar := hstk.bit (Counts.constant id 0)
  have hstk' := hstk.drop (Counts.constant id 1)
  have hb0 := hrem.bit (Counts.constant id 0)
  have hb1 := hrem.bit (Counts.constant id 1)
  have hb2 := hrem.bit (Counts.constant id 2)
  have ha3 := hrem.drop (Counts.constant id 3)
  have mkPack {rm ac sk : List Bool → List Bool} (hrm : Writes id rm) (hac : Writes id ac) (hsk : Writes id sk) :
      Writes id (fun st => packPol (indexOnes.apply false st).length (rm st) (ac st) (sk st)) :=
    (((hm.unary.append hrm.length.unary).append hrm).append hac).append hsk
  have hlit := mkPack ha3 hacc hstk'
  have hua3 := hasUnary_tests ha3
  have hiv := ha3.ones
  have hremI := ha3.drop (hiv.add (Counts.constant id 1))
  have hacc' : Writes id (fun st =>
      let m := (indexOnes.apply false st).length
      let r0 := st.drop (m + 1)
      let rl := (indexOnes.apply false r0).length
      let r1 := r0.drop (rl + 1)
      let acc := (r1.drop rl).take (2 * m)
      let par := ((r1.drop rl).drop (2 * m))[0]?.getD false
      let iv := (indexOnes.apply false ((r1.take rl).drop 3)).length
      List.ofFn fun t : Fin acc.length => acc[t.val]?.getD false || decide (t.val = 2 * iv + if par then 1 else 0)) := by
    let parFn (st : List Bool) :=
      let m := (indexOnes.apply false st).length
      let r0 := st.drop (m + 1)
      let rl := (indexOnes.apply false r0).length
      let r1 := r0.drop (rl + 1)
      ((r1.drop rl).drop (2 * m))[0]?.getD false
    have hbit : Counts id (fun st => if parFn st then 1 else 0) :=
      (hpar.weight (Counts.constant id 1)).same fun st => by
        change (if parFn st = true then 1 else 0) = if parFn st = true then 1 else 0; rfl
    have hpos' : Counts id (fun st =>
        let m := (indexOnes.apply false st).length
        let r0 := st.drop (m + 1)
        let rl := (indexOnes.apply false r0).length
        let r1 := r0.drop (rl + 1)
        let par := ((r1.drop rl).drop (2 * m))[0]?.getD false
        let iv := (indexOnes.apply false ((r1.take rl).drop 3)).length
        2 * iv + if par then 1 else 0) :=
      ((Counts.constant id 2).mul hiv).add hbit
    exact Writes.digits hacc.length _
      (((hacc.row _).bit (Counts.column id _)).or ((Counts.column id _).equal (hpos'.row _)))
  have hinp := Writes.branch hua3 (mkPack hremI hacc' hstk') idW
  have hneg := mkPack ha3 hacc ((hpar.not.append hstk').eq fun _ => rfl)
  have hrepPar : Writes id (fun st =>
      let m := (indexOnes.apply false st).length
      let r0 := st.drop (m + 1)
      let rl := (indexOnes.apply false r0).length
      let r1 := r0.drop (rl + 1)
      let par := ((r1.drop rl).drop (2 * m))[0]?.getD false
      let kv := (indexOnes.apply false ((r1.take rl).drop 3)).length
      List.replicate kv par) := by
    let kvFn (st : List Bool) :=
      let m := (indexOnes.apply false st).length
      let r0 := st.drop (m + 1)
      let rl := (indexOnes.apply false r0).length
      let r1 := r0.drop (rl + 1)
      (indexOnes.apply false ((r1.take rl).drop 3)).length
    let parFn (st : List Bool) :=
      let m := (indexOnes.apply false st).length
      let r0 := st.drop (m + 1)
      let rl := (indexOnes.apply false r0).length
      let r1 := r0.drop (rl + 1)
      ((r1.drop rl).drop (2 * m))[0]?.getD false
    exact (Writes.rows (hiv : Counts id kvFn) (fun st _ => [parFn st]) (hpar.row kvFn)).eq fun st => by
      have aux : ∀ k (b : Bool), (List.finRange k).flatMap (fun _ => [b]) = List.replicate k b := by
        intro k b; induction k with
        | zero => rfl
        | succ k ih => rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.replicate_succ]; exact congrArg (b :: ·) ih
      exact aux (kvFn st) (parFn st)
  have hfan := Writes.branch hua3 (mkPack hremI hacc (hrepPar.append hstk')) idW
  have hraw := Writes.branch hok
    (Writes.branch (hb0.not.and hb1.not) hlit
      (Writes.branch ((hb0.not.and hb1).and hb2.not) hinp
        (Writes.branch ((hb0.not.and hb1).and hb2) hneg
          (Writes.branch (hb0.and hb1.not) hfan idW)))) idW
  obtain ⟨G, hG⟩ : Writes id formulaPolStep :=
    (Writes.branch (hraw.length.le idW.length) hraw idW).eq fun st => by
      dsimp only [formulaPolStep, packPol, id]
      simp only [Bool.and_assoc, List.append_assoc, List.singleton_append, decide_eq_true_eq]
  exact ⟨G, funext hG⟩

private theorem packPol_unpack (m : Nat) (rem acc stk : List Bool) (ha : acc.length = 2 * m) :
    let st := packPol m rem acc stk
    (indexOnes.apply false st).length = m ∧
    (readUnary st).isSome = true ∧
    st.drop (m + 1) = unary rem.length ++ rem ++ acc ++ stk ∧
    (indexOnes.apply false (st.drop (m + 1))).length = rem.length ∧
    (readUnary (st.drop (m + 1))).isSome = true ∧
    (st.drop (m + 1)).drop (rem.length + 1) = rem ++ acc ++ stk ∧
    ((st.drop (m + 1)).drop (rem.length + 1)).take rem.length = rem ∧
    (((st.drop (m + 1)).drop (rem.length + 1)).drop rem.length).take (2 * m) = acc ∧
    (((st.drop (m + 1)).drop (rem.length + 1)).drop rem.length).drop (2 * m) = stk := by
  have h1 : packPol m rem acc stk = unary m ++ (unary rem.length ++ rem ++ acc ++ stk) := by
    simp [packPol, List.append_assoc]
  have hu1 := readUnary_encode m (unary rem.length ++ rem ++ acc ++ stk)
  have hu2 := readUnary_encode rem.length (rem ++ acc ++ stk)
  have hm : (indexOnes.apply false (packPol m rem acc stk)).length = m := by
    rw [h1, (readUnary_some_vals hu1).1]
  have hd1 : (packPol m rem acc stk).drop (m + 1) = unary rem.length ++ rem ++ acc ++ stk := by
    rw [h1, (readUnary_some_vals hu1).2]
  have hrl : (indexOnes.apply false ((packPol m rem acc stk).drop (m + 1))).length = rem.length := by
    rw [hd1, show unary rem.length ++ rem ++ acc ++ stk = unary rem.length ++ (rem ++ acc ++ stk) by simp [List.append_assoc],
      (readUnary_some_vals hu2).1]
  have hd2 : ((packPol m rem acc stk).drop (m + 1)).drop (rem.length + 1) = rem ++ acc ++ stk := by
    rw [hd1, show unary rem.length ++ rem ++ acc ++ stk = unary rem.length ++ (rem ++ acc ++ stk) by simp [List.append_assoc],
      (readUnary_some_vals hu2).2]
  refine ⟨hm, by rw [h1, hu1]; rfl, hd1, hrl, by
    rw [hd1, show unary rem.length ++ rem ++ acc ++ stk = unary rem.length ++ (rem ++ acc ++ stk) by simp [List.append_assoc], hu2]; rfl,
    hd2, ?_, ?_, ?_⟩
  · rw [hd2, List.append_assoc, List.take_left]
  · rw [hd2, List.append_assoc, List.drop_left, ← ha, List.take_left]
  · rw [hd2, List.append_assoc, List.drop_left, ← ha, List.drop_left]

private theorem formulaPolStep_nil (m : Nat) (rem acc : List Bool) (ha : acc.length = 2 * m) :
    formulaPolStep (packPol m rem acc []) = packPol m rem acc [] := by
  obtain ⟨hm, _, hd1, hrl, _, hd2, _, _, hstk⟩ := packPol_unpack m rem acc [] ha
  dsimp only [formulaPolStep]
  rw [hm, hrl, hstk, hd2, hd1]
  simp

private def mergePol {m : Nat} (acc : List Bool) (pol : Fin m → Bool × Bool) : List Bool :=
  List.ofFn fun t : Fin (2 * m) =>
    acc[t.val]?.getD false ||
      if t.val % 2 = 0 then (pol ⟨t.val / 2, by omega⟩).1 else (pol ⟨t.val / 2, by omega⟩).2

private theorem mergePol_length {m : Nat} (acc : List Bool) (pol : Fin m → Bool × Bool) :
    (mergePol acc pol).length = 2 * m := List.length_ofFn

private def fSteps {α : Type} : UnboundedFormula α → Nat
  | .literal _ => 1
  | .input _ => 1
  | .neg p => 1 + fSteps p
  | .all ch => 1 + ∑ i, fSteps (ch i)
  | .any ch => 1 + ∑ i, fSteps (ch i)

private theorem encodeFormula_three_le {m : Nat} (f : UnboundedFormula (Fin m)) :
    3 ≤ (encodeFormula f).length := by
  cases f <;> simp [encodeFormula, unary_length]

private theorem fSteps_le_len {m : Nat} (f : UnboundedFormula (Fin m)) :
    fSteps f ≤ (encodeFormula f).length := by
  induction f with
  | literal _ => simp [fSteps, encodeFormula]
  | input _ => simp [fSteps, encodeFormula]
  | neg p ih => simp [fSteps, encodeFormula]; omega
  | all ch ih | any ch ih =>
    simp only [fSteps, encodeFormula, List.length_append, List.length_cons, List.length_nil,
      unary_length, List.length_flatMap]
    have hsum : ∑ i, fSteps (ch i) ≤ ((List.finRange _).map fun i => (encodeFormula (ch i)).length).sum := by
      have aux : ∀ k (g h : Fin k → Nat), (∀ i, g i ≤ h i) → ∑ i, g i ≤ ((List.finRange k).map h).sum := by
        intro k; induction k with
        | zero => intros; simp
        | succ k ihk =>
          intro g h hgh
          rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
          exact Nat.add_le_add (hgh 0) (ihk _ _ fun i => hgh i.succ)
      exact aux _ _ _ ih
    omega

private theorem packPol_step_of_eq (m : Nat) (rem acc stk rem' acc' stk' : List Bool)
    (hle : (packPol m rem' acc' stk').length ≤ (packPol m rem acc stk).length)
    (heq : (if (packPol m rem' acc' stk').length ≤ (packPol m rem acc stk).length
            then packPol m rem' acc' stk' else packPol m rem acc stk) =
           formulaPolStep (packPol m rem acc stk)) :
    formulaPolStep (packPol m rem acc stk) = packPol m rem' acc' stk' := by
  rw [← heq, ite_eq_left hle]

private theorem formulaPol_run {m : Nat} (f : UnboundedFormula (Fin m)) (par : Bool)
    (tail acc stk : List Bool) (ha : acc.length = 2 * m) :
    formulaPolStep^[fSteps f] (packPol m (encodeFormula f ++ tail) acc (par :: stk)) =
      packPol m tail (mergePol acc (formulaPolarity par f)) stk := by
  induction f generalizing par tail acc stk with
  | literal b =>
    obtain ⟨hm, hu1, hd1, hrl, hu2, hd2, hrem, hacc, hstk⟩ := packPol_unpack m (encodeFormula (.literal b) ++ tail) acc (par :: stk) ha
    have hstep : formulaPolStep (packPol m (encodeFormula (.literal b : UnboundedFormula (Fin m)) ++ tail) acc (par :: stk)) =
        packPol m tail acc stk := by
      have hlen3 : 3 ≤ (encodeFormula (.literal b : UnboundedFormula (Fin m)) ++ tail).length := by simp [encodeFormula]
      have hfit : (encodeFormula (.literal b : UnboundedFormula (Fin m)) ++ tail).length + 2 * m ≤
          (encodeFormula (.literal b : UnboundedFormula (Fin m)) ++ tail ++ acc ++ par :: stk).length := by simp [ha]; omega
      have hlenLe : (packPol m tail acc stk).length ≤
          (packPol m (encodeFormula (.literal b : UnboundedFormula (Fin m)) ++ tail) acc (par :: stk)).length := by
        simp [packPol, encodeFormula, unary_length]; omega
      dsimp only [formulaPolStep]
      rw [hm, hrl, hrem, hacc, hstk, hd2, hu2, hu1]
      simp only [hlen3, hfit, decide_true, Bool.and_true, List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
      simp only [encodeFormula, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact ite_eq_left (by simp [packPol, unary_length]; omega)
    rw [show fSteps (.literal b) = 1 from rfl, Function.iterate_one, hstep]
    refine congrArg (fun x => packPol m tail x stk) ?_
    apply List.ext_getElem
    · simp [mergePol, ha]
    · intro t ht _; simp [mergePol, formulaPolarity, List.getElem?_eq_getElem ht]
  | input i =>
    obtain ⟨hm, hu1, hd1, hrl, hu2, hd2, hrem, hacc, hstk⟩ := packPol_unpack m (encodeFormula (.input i) ++ tail) acc (par :: stk) ha
    have hui := readUnary_encode i.val tail
    have h1 : (indexOnes.apply false (unary i.val ++ tail)).length = i.val := (readUnary_some_vals hui).1
    have h2 : (unary i.val ++ tail).drop (i.val + 1) = tail := (readUnary_some_vals hui).2
    let acc' := List.ofFn fun t : Fin acc.length =>
      acc[t.val]?.getD false || decide (t.val = 2 * i.val + if par then 1 else 0)
    have hstep : formulaPolStep (packPol m (encodeFormula (.input i) ++ tail) acc (par :: stk)) =
        packPol m tail acc' stk := by
      have hlen3 : 3 ≤ (encodeFormula (.input i : UnboundedFormula (Fin m)) ++ tail).length := by simp [encodeFormula]
      have hfit : (encodeFormula (.input i : UnboundedFormula (Fin m)) ++ tail).length + 2 * m ≤
          (encodeFormula (.input i : UnboundedFormula (Fin m)) ++ tail ++ acc ++ par :: stk).length := by simp [ha]; omega
      have hlenLe : (packPol m tail acc' stk).length ≤
          (packPol m (encodeFormula (.input i : UnboundedFormula (Fin m)) ++ tail) acc (par :: stk)).length := by
        simp [packPol, acc', encodeFormula, unary_length]; omega
      dsimp only [formulaPolStep]
      rw [hm, hrl, hrem, hacc, hstk, hd2, hu2, hu1]
      simp only [hlen3, hfit, decide_true, Bool.and_true, List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
      simp only [encodeFormula, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.drop_succ_cons, List.drop_zero,
        hui, Option.isSome_some, h1, h2, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      dsimp only [acc']
      exact ite_eq_left (by simp [packPol, unary_length]; omega)
    rw [show fSteps (.input i) = 1 from rfl, Function.iterate_one, hstep]
    refine congrArg (fun x => packPol m tail x stk) ?_
    apply List.ext_getElem
    · simp [acc', mergePol, ha]
    · intro t ht1 _
      have ht : t < 2 * m := by rw [← ha]; dsimp only [acc'] at ht1; rw [List.length_ofFn] at ht1; exact ht1
      simp only [acc', List.getElem_ofFn, mergePol, formulaPolarity, Fin.ext_iff]
      congr 1; apply Bool.eq_iff_iff.mpr
      cases par <;> by_cases hev : t % 2 = 0 <;>
        (simp only [hev, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, Nat.add_zero];
          split_ifs <;> simp <;> omega)
  | neg p ih =>
    obtain ⟨hm, hu1, hd1, hrl, hu2, hd2, hrem, hacc, hstk⟩ := packPol_unpack m (encodeFormula (.neg p) ++ tail) acc (par :: stk) ha
    have hstep : formulaPolStep (packPol m (encodeFormula (.neg p) ++ tail) acc (par :: stk)) =
        packPol m (encodeFormula p ++ tail) acc ((!par) :: stk) := by
      have hlen3 : 3 ≤ (encodeFormula (.neg p : UnboundedFormula (Fin m)) ++ tail).length := by simp [encodeFormula]
      have hfit : (encodeFormula (.neg p : UnboundedFormula (Fin m)) ++ tail).length + 2 * m ≤
          (encodeFormula (.neg p : UnboundedFormula (Fin m)) ++ tail ++ acc ++ par :: stk).length := by simp [ha]; omega
      have hlenLe : (packPol m (encodeFormula p ++ tail) acc ((!par) :: stk)).length ≤
          (packPol m (encodeFormula (.neg p : UnboundedFormula (Fin m)) ++ tail) acc (par :: stk)).length := by
        simp [packPol, encodeFormula, unary_length]; omega
      dsimp only [formulaPolStep]
      rw [hm, hrl, hrem, hacc, hstk, hd2, hu2, hu1]
      simp only [hlen3, hfit, decide_true, Bool.and_true, List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
      simp only [encodeFormula, List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.drop_succ_cons, List.drop_zero, Bool.not_false, Bool.not_true,
        Bool.and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_left (by simp [packPol, unary_length]; omega)
    rw [show fSteps (.neg p) = fSteps p + 1 from by simp [fSteps]; omega,
      Function.iterate_succ_apply, hstep, ih (!par) tail acc stk ha]
    rfl
  | @all k ch ih | @any k ch ih =>
    have hrunList : ∀ (c : Nat) (fs : Fin c → UnboundedFormula (Fin m))
        (ihf : ∀ i p tl ac sk, ac.length = 2 * m →
          formulaPolStep^[fSteps (fs i)] (packPol m (encodeFormula (fs i) ++ tl) ac (p :: sk)) =
            packPol m tl (mergePol ac (formulaPolarity p (fs i))) sk)
        (tl ac sk : List Bool), ac.length = 2 * m →
        formulaPolStep^[∑ i, fSteps (fs i)]
          (packPol m ((List.finRange c).flatMap (fun i => encodeFormula (fs i)) ++ tl) ac (List.replicate c par ++ sk)) =
          packPol m tl (mergePol ac fun j =>
            ((List.finRange c).any fun i => (formulaPolarity par (fs i) j).1,
             (List.finRange c).any fun i => (formulaPolarity par (fs i) j).2)) sk := by
      intro c; induction c with
      | zero =>
        intro _ _ tl ac sk hac
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Function.iterate_zero_apply,
          List.finRange_zero, List.flatMap_nil, List.nil_append, List.replicate_zero, List.any_nil]
        congr 2; apply List.ext_getElem
        · simp [mergePol, hac]
        · intro t ht _; simp [mergePol, List.getElem?_eq_getElem ht]
      | succ c ihc =>
        intro fs ihf tl ac sk hac
        rw [Fin.sum_univ_succ, Nat.add_comm, Function.iterate_add_apply,
          List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc,
          List.replicate_succ, List.cons_append]
        rw [ihf 0 par _ ac _ hac]
        rw [ihc (fun i => fs i.succ) (fun i => ihf i.succ) tl _ sk (mergePol_length _ _)]
        refine congrArg (fun x => packPol m tl x sk) ?_
        apply List.ext_getElem
        · simp [mergePol]
        · intro t ht _
          have ht' : t < 2 * m := by simpa [mergePol] using ht
          simp only [mergePol, List.getElem_ofFn, List.getElem?_ofFn, ht', ↓reduceDIte,
            Option.getD_some, List.any_cons, List.any_map, Function.comp_def]
          split_ifs <;> simp [Bool.or_assoc]
    let flat := (List.finRange k).flatMap fun i => encodeFormula (ch i)
    have huk := readUnary_encode k (flat ++ tail)
    have h1 : (indexOnes.apply false (unary k ++ (flat ++ tail))).length = k := (readUnary_some_vals huk).1
    have h2 : (unary k ++ (flat ++ tail)).drop (k + 1) = flat ++ tail := (readUnary_some_vals huk).2
    have hstep : ∀ (tag : Bool),
        formulaPolStep (packPol m (true :: false :: tag :: (unary k ++ (flat ++ tail))) acc (par :: stk)) =
          packPol m (flat ++ tail) acc (List.replicate k par ++ stk) := by
      intro tag
      obtain ⟨hm, hu1, _, hrl, hu2, hd2, hrem, hacc, hstk⟩ :=
        packPol_unpack m (true :: false :: tag :: (unary k ++ (flat ++ tail))) acc (par :: stk) ha
      have hlen3 : 3 ≤ (true :: false :: tag :: (unary k ++ (flat ++ tail))).length := by simp
      have hfit : (true :: false :: tag :: (unary k ++ (flat ++ tail))).length + 2 * m ≤
          (true :: false :: tag :: (unary k ++ (flat ++ tail)) ++ acc ++ par :: stk).length := by simp [ha]; omega
      dsimp only [formulaPolStep]
      rw [hm, hrl, hrem, hacc, hstk, hd2, hu2, hu1]
      simp only [hlen3, hfit, decide_true, Bool.true_and, Bool.and_true]
      simp only [List.length_cons, Nat.zero_lt_succ, decide_true, ↓reduceIte]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.drop_succ_cons, List.drop_zero, huk, Option.isSome_some, h1, h2,
        Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      have hlenLe : (packPol m (flat ++ tail) acc (List.replicate k par ++ stk)).length ≤
          (packPol m (true :: false :: tag :: (unary k ++ (flat ++ tail))) acc (par :: stk)).length := by
        simp [packPol, unary_length]; omega
      exact ite_eq_left hlenLe
    dsimp only [fSteps]
    rw [Nat.add_comm 1, Function.iterate_succ_apply]
    simp only [encodeFormula, List.append_assoc, List.cons_append, List.nil_append]
    first | rw [show (List.finRange k).flatMap (fun i => encodeFormula (ch i)) = flat from rfl, hstep false]
          | rw [show (List.finRange k).flatMap (fun i => encodeFormula (ch i)) = flat from rfl, hstep true]
    exact hrunList k ch ih tail acc stk ha

private theorem formulaPol_eval {m : Nat} (f : UnboundedFormula (Fin m)) (tail : List Bool) :
    let rem := encodeFormula f ++ tail
    formulaPolStep^[rem.length] (packPol m rem (List.replicate (2 * m) false) [false]) =
      packPol m tail (List.ofFn fun t : Fin (2 * m) =>
        if t.val % 2 = 0 then (formulaPolarity false f ⟨t.val / 2, by omega⟩).1
        else (formulaPolarity false f ⟨t.val / 2, by omega⟩).2) [] := by
  have hle : fSteps f ≤ (encodeFormula f ++ tail).length :=
    (fSteps_le_len f).trans (by simp)
  have hsplit : (encodeFormula f ++ tail).length = ((encodeFormula f ++ tail).length - fSteps f) + fSteps f := by omega
  dsimp only
  rw [hsplit, Function.iterate_add_apply, formulaPol_run f false tail _ [] (List.length_replicate)]
  have hfix : ∀ s, formulaPolStep^[s] (packPol m tail (mergePol (List.replicate (2 * m) false) (formulaPolarity false f)) []) =
      packPol m tail (mergePol (List.replicate (2 * m) false) (formulaPolarity false f)) [] := by
    intro s; induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply, formulaPolStep_nil _ _ _ (mergePol_length _ _), ih]
  rw [hfix]; congr 2; apply List.ext_getElem
  · simp [mergePol]
  · intro t ht _
    have ht' : t < 2 * m := by simpa [mergePol] using ht
    simp only [mergePol, List.getElem_ofFn, List.getElem?_replicate, ht', ↓reduceIte, Option.getD_some, Bool.false_or]

private def packCirc (n g k : Nat) (rem tbl : List Bool) : List Bool :=
  unary n ++ unary g ++ unary k ++ unary rem.length ++ rem ++ tbl

private def circuitPolStep (st : List Bool) : List Bool :=
  let n := (indexOnes.apply false st).length
  let r0 := st.drop (n + 1)
  let g := (indexOnes.apply false r0).length
  let r1 := r0.drop (g + 1)
  let k := (indexOnes.apply false r1).length
  let r2 := r1.drop (k + 1)
  let rl := (indexOnes.apply false r2).length
  let r3 := r2.drop (rl + 1)
  let rem := r3.take rl
  let tbl := r3.drop rl
  let raw :=
    if decide (k < g) then
      let m := n + k
      let fRes := formulaPolStep^[rl] (packPol m rem (List.replicate (2 * m) false) [false])
      let fm := (indexOnes.apply false fRes).length
      let fr0 := fRes.drop (fm + 1)
      let frl := (indexOnes.apply false fr0).length
      let fr1 := fr0.drop (frl + 1)
      let rem' := fr1.take frl
      let gPol := (fr1.drop frl).take (2 * m)
      let row := List.ofFn fun t : Fin (2 * n) =>
        let j := t.val / 2
        let isNeg := decide (t.val % 2 = 1)
        decide (∃ u : Fin m,
          let gp := gPol[2 * u.val]?.getD false
          let gn := gPol[2 * u.val + 1]?.getD false
          let up := tbl[u.val * (2 * n) + 2 * j]?.getD false
          let un := tbl[u.val * (2 * n) + 2 * j + 1]?.getD false
          (if isNeg then (gp && un) || (gn && up) else (gp && up) || (gn && un)) = true)
      let tbl' := tbl.take (m * (2 * n)) ++ row ++ tbl.drop ((m + 1) * (2 * n))
      packCirc n g (k + 1) rem' tbl'
    else st
  if raw.length ≤ st.length then raw else st

private theorem circuitPolStep_len (st : List Bool) : (circuitPolStep st).length ≤ st.length := by
  dsimp only [circuitPolStep]; split_ifs <;> omega

private theorem circuitPolStep_computes : Computes circuitPolStep := by
  let idW := Writes.input (id : List Bool → List Bool)
  have hn := idW.ones
  have hr0 := idW.drop (hn.add (Counts.constant id 1))
  have hg := hr0.ones
  have hr1 := hr0.drop (hg.add (Counts.constant id 1))
  have hk := hr1.ones
  have hr2 := hr1.drop (hk.add (Counts.constant id 1))
  have hrl := hr2.ones
  have hr3 := hr2.drop (hrl.add (Counts.constant id 1))
  have hrem := hr3.take hrl
  have htbl := hr3.drop hrl
  have hm := hn.add hk
  have hfInit := (((hm.unary.append hrem.length.unary).append hrem).append
    (count_replicate ((Counts.constant id 2).mul hm) false)).append (Writes.fixed id [false])
  have hfRes := Writes.iterate hrl (fun st s => formulaPolStep^[s] (packPol _ _ _ [false]))
    hfInit ((Writes.input _).map formulaPolStep_computes |>.eq fun _ => (Function.iterate_succ_apply' _ _ _).symm)
    (fun _ _ _ => by rw [Function.iterate_succ_apply']; exact formulaPolStep_len _)
  have hfm := hfRes.ones
  have hfr0 := hfRes.drop (hfm.add (Counts.constant id 1))
  have hfrl := hfr0.ones
  have hfr1 := hfr0.drop (hfrl.add (Counts.constant id 1))
  have hrem' := hfr1.take hfrl
  have hgPol := (hfr1.drop hfrl).take ((Counts.constant id 2).mul hm)
  have h2n := (Counts.constant id 2).mul hn
  have hrow : Writes id (fun st =>
      let n := (indexOnes.apply false st).length
      let r0 := st.drop (n + 1)
      let g := (indexOnes.apply false r0).length
      let r1 := r0.drop (g + 1)
      let k := (indexOnes.apply false r1).length
      let r2 := r1.drop (k + 1)
      let rl := (indexOnes.apply false r2).length
      let r3 := r2.drop (rl + 1)
      let rem := r3.take rl
      let tbl := r3.drop rl
      let m := n + k
      let fRes := formulaPolStep^[rl] (packPol m rem (List.replicate (2 * m) false) [false])
      let fm := (indexOnes.apply false fRes).length
      let fr0 := fRes.drop (fm + 1)
      let frl := (indexOnes.apply false fr0).length
      let fr1 := fr0.drop (frl + 1)
      let gPol := (fr1.drop frl).take (2 * m)
      List.ofFn fun t : Fin (2 * n) =>
        let j := t.val / 2
        let isNeg := decide (t.val % 2 = 1)
        decide (∃ u : Fin m,
          let gp := gPol[2 * u.val]?.getD false
          let gn := gPol[2 * u.val + 1]?.getD false
          let up := tbl[u.val * (2 * n) + 2 * j]?.getD false
          let un := tbl[u.val * (2 * n) + 2 * j + 1]?.getD false
          (if isNeg then (gp && un) || (gn && up) else (gp && up) || (gn && un)) = true)) := by
    let n2 (st : List Bool) := 2 * (indexOnes.apply false st).length
    let mFn (st : List Bool) :=
      let n := (indexOnes.apply false st).length
      let r0 := st.drop (n + 1)
      let g := (indexOnes.apply false r0).length
      let r1 := r0.drop (g + 1)
      n + (indexOnes.apply false r1).length
    let rmFn (z : Rows n2) := mFn z.1
    have rt := Counts.column id n2
    have rm : Counts (rowInput id n2) rmFn := hm.row n2
    have r2n := h2n.row n2
    have rj := rt.div (Counts.constant _ 2)
    have risN := (rt.mod (Counts.constant _ 2)).equal (Counts.constant _ 1)
    have rgP := hgPol.row n2
    have rtb := htbl.row n2
    have cu := Counts.column (rowInput id n2) rmFn
    have cj := rj.row rmFn
    have c2n := r2n.row rmFn
    have cisN : Tests (rowInput (rowInput id n2) rmFn) (fun z => decide (z.1.2.val % 2 = 1)) := risN.row rmFn
    have cgP := rgP.row rmFn
    have ctb := rtb.row rmFn
    have c2u := (Counts.constant _ 2).mul cu
    have cgp := cgP.bit c2u
    have cgn := cgP.bit (c2u.add (Counts.constant _ 1))
    have cbase := (cu.mul c2n).add ((Counts.constant _ 2).mul cj)
    have cup := ctb.bit cbase
    have cun := ctb.bit (cbase.add (Counts.constant _ 1))
    have cbody := cisN.cond ((cgp.and cun).or (cgn.and cup)) ((cgp.and cup).or (cgn.and cun))
    exact Writes.digits h2n _ (Tests.some rm _ cbody)
  have htbl' := ((htbl.take (hm.mul h2n)).append hrow).append (htbl.drop ((hm.add (Counts.constant id 1)).mul h2n))
  have hpack := ((((hn.unary.append hg.unary).append (hk.add (Counts.constant id 1)).unary).append hrem'.length.unary).append hrem').append htbl'
  have hraw := Writes.branch (hk.lt hg) hpack idW
  obtain ⟨G, hG⟩ : Writes id circuitPolStep :=
    (Writes.branch (hraw.length.le idW.length) hraw idW).eq fun st => by
      dsimp only [circuitPolStep, packCirc, id]
      simp only [decide_eq_true_eq, List.append_assoc]
  exact ⟨G, funext hG⟩

private theorem syntacticGraphBits_computes_aux : Computes syntacticGraphBits := by
  -- Compute row `C.output` for any encoded circuit `cBits` with `n` inputs.
  let evalOutRow (n : Nat) (cBits : List Bool) : List Bool :=
    let g := (indexOnes.apply false cBits).length
    let r0 := cBits.drop (g + 1)
    let out := (indexOnes.apply false r0).length
    let gates := r0.drop (out + 1)
    let initTbl := List.ofFn fun t : Fin ((n + g) * (2 * n)) =>
      let w := t.val / (2 * n)
      let off := t.val % (2 * n)
      if 0 < n then decide (w < n ∧ off = 2 * w) else false
    let res := circuitPolStep^[g] (packCirc n g 0 gates initTbl)
    let rn := (indexOnes.apply false res).length
    let rr0 := res.drop (rn + 1)
    let rg := (indexOnes.apply false rr0).length
    let rr1 := rr0.drop (rg + 1)
    let rk := (indexOnes.apply false rr1).length
    let rr2 := rr1.drop (rk + 1)
    let rrl := (indexOnes.apply false rr2).length
    let tbl := (rr2.drop (rrl + 1)).drop rrl
    (tbl.drop (out * (2 * n))).take (2 * n)
  have hevalOut_spec : ∀ {n : Nat} (C : BooleanCircuit n),
      evalOutRow n (encodeCircuit C) =
        List.ofFn fun t : Fin (2 * n) =>
          if t.val % 2 = 0 then (circuitPolarity C ⟨t.val / 2, by omega⟩).1
          else (circuitPolarity C ⟨t.val / 2, by omega⟩).2 := by
    intro n C
    let g := C.gateCount
    let tblOf (k : Nat) (hk : k ≤ g) : List Bool :=
      List.ofFn fun t : Fin ((n + g) * (2 * n)) =>
        if hpos : 0 < n then
          let w := t.val / (2 * n)
          let off := t.val % (2 * n)
          if hw : w < n + k then
            let p := circuitPrefixPolarity C k hk ⟨w, hw⟩ ⟨off / 2, by
              have : off < 2 * n := Nat.mod_lt _ (by omega); omega⟩
            if off % 2 = 0 then p.1 else p.2
          else false
        else false
    let tailOf (k : Nat) (hk : k ≤ g) : List Bool :=
      (List.finRange (g - k)).flatMap fun d => encodeFormula (C.gate ⟨k + d.val, by omega⟩)
    have hrun : ∀ (k : Nat) (hk : k ≤ g),
        circuitPolStep^[k] (packCirc n g 0 (tailOf 0 (Nat.zero_le g)) (tblOf 0 (Nat.zero_le g))) =
          packCirc n g k (tailOf k hk) (tblOf k hk) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
        have htailSplit : tailOf k (Nat.le_of_succ_le hk) =
            encodeFormula (C.gate ⟨k, hk⟩) ++ tailOf (k + 1) hk := by
          dsimp only [tailOf]
          have hsub : g - k = (g - (k + 1)) + 1 := by omega
          have hcast : ∀ {a b : Nat} (e : a = b) (f : ∀ r, r < b → List Bool),
              (List.finRange a).flatMap (fun d => f d.val (e ▸ d.isLt)) =
              (List.finRange b).flatMap (fun d => f d.val d.isLt) := by rintro _ _ rfl _; rfl
          rw [hcast hsub (fun r hr => encodeFormula (C.gate ⟨k + r, by omega⟩)),
            List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          congr 1; apply List.flatMap_congr; intro d _; dsimp [Function.comp_def]
          have hidx : (⟨k + (d.val + 1), by have hdl := d.isLt; have hge : g = C.gateCount := rfl; omega⟩ : Fin C.gateCount) =
              ⟨k + 1 + d.val, by have hdl := d.isLt; have hge : g = C.gateCount := rfl; omega⟩ := Fin.ext (by simp only; omega)
          exact congrArg (fun idx => encodeFormula (C.gate idx)) hidx
        have hu := fun (a : Nat) (b : List Bool) => readUnary_some_vals (readUnary_encode a b)
        let gPolLst : List Bool := List.ofFn fun t : Fin (2 * (n + k)) =>
          if t.val % 2 = 0 then (formulaPolarity false (C.gate ⟨k, hk⟩) ⟨t.val / 2, by simp only; omega⟩).1
          else (formulaPolarity false (C.gate ⟨k, hk⟩) ⟨t.val / 2, by simp only; omega⟩).2
        have hfEv : formulaPolStep^[(tailOf k (Nat.le_of_succ_le hk)).length]
            (packPol (n + k) (tailOf k (Nat.le_of_succ_le hk)) (List.replicate (2 * (n + k)) false) [false]) =
            packPol (n + k) (tailOf (k + 1) hk) gPolLst [] := by
          have := formulaPol_eval (C.gate ⟨k, hk⟩) (tailOf (k + 1) hk)
          rwa [← htailSplit] at this
        have hup := packPol_unpack (n + k) (tailOf (k + 1) hk) gPolLst [] List.length_ofFn
        dsimp only [circuitPolStep]
        have hp1 : packCirc n g k (tailOf k (Nat.le_of_succ_le hk)) (tblOf k (Nat.le_of_succ_le hk)) =
            unary n ++ (unary g ++ (unary k ++ (unary (tailOf k (Nat.le_of_succ_le hk)).length ++
              (tailOf k (Nat.le_of_succ_le hk) ++ tblOf k (Nat.le_of_succ_le hk))))) := by
          simp [packCirc, List.append_assoc]
        rw [hp1]
        simp only [(hu n _).1, (hu n _).2, (hu g _).1, (hu g _).2, (hu k _).1, (hu k _).2,
          (hu (tailOf k (Nat.le_of_succ_le hk)).length _).1, (hu (tailOf k (Nat.le_of_succ_le hk)).length _).2,
          List.take_left, List.drop_left]
        have hfResEq : formulaPolStep^[(tailOf k (Nat.le_of_succ_le hk)).length]
            (packPol (n + k) (tailOf k (Nat.le_of_succ_le hk)) (List.replicate (2 * (n + k)) false) [false]) =
            packPol (n + k) (tailOf (k + 1) hk) gPolLst [] := hfEv
        simp only [hfResEq]
        rw [hup.1, hup.2.2.2.1, hup.2.2.2.2.2.2.1, hup.2.2.2.2.2.2.2.1]
        have htblEq : (tblOf k (Nat.le_of_succ_le hk)).take ((n + k) * (2 * n)) ++
            (List.ofFn fun t : Fin (2 * n) =>
              decide (∃ u : Fin (n + k),
                let gp := gPolLst[2 * u.val]?.getD false
                let gn := gPolLst[2 * u.val + 1]?.getD false
                let up := (tblOf k (Nat.le_of_succ_le hk))[u.val * (2 * n) + 2 * (t.val / 2)]?.getD false
                let un := (tblOf k (Nat.le_of_succ_le hk))[u.val * (2 * n) + 2 * (t.val / 2) + 1]?.getD false
                (if decide (t.val % 2 = 1) then (gp && un) || (gn && up) else (gp && up) || (gn && un)) = true)) ++
            (tblOf k (Nat.le_of_succ_le hk)).drop ((n + k + 1) * (2 * n)) = tblOf (k + 1) hk := by
          apply List.ext_getElem
          · simp only [tblOf, List.length_append, List.length_take, List.length_drop, List.length_ofFn]
            have h1 : (n + k) * (2 * n) ≤ (n + g) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
            have h2 : (n + k + 1) * (2 * n) ≤ (n + g) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul (n + k)] at h2 ⊢
            rw [min_eq_left h1]; omega
          · intro t ht1 ht2
            have ht : t < (n + g) * (2 * n) := by simpa [tblOf] using ht2
            cases n with
            | zero => simp at ht
            | succ n' =>
              have hpos : 0 < n' + 1 := Nat.zero_lt_succ n'
              have hlen1 : ((tblOf k (Nat.le_of_succ_le hk)).take ((n' + 1 + k) * (2 * (n' + 1)))).length =
                  (n' + 1 + k) * (2 * (n' + 1)) := by
                simp only [tblOf, List.length_take, List.length_ofFn]
                exact min_eq_left (Nat.mul_le_mul_right _ (by omega))
              by_cases hlt1 : t < (n' + 1 + k) * (2 * (n' + 1))
              · rw [List.getElem_append_left (by simp only [List.length_append, hlen1, List.length_ofFn]; omega),
                  List.getElem_append_left (by omega), List.getElem_take]
                simp only [tblOf, List.getElem_ofFn, hpos, ↓reduceDIte]
                have hw : t / (2 * (n' + 1)) < n' + 1 + k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt1
                simp only [hw, show t / (2 * (n' + 1)) < n' + 1 + (k + 1) by omega, ↓reduceDIte, circuitPrefixPolarity]
              · have hge1 : (n' + 1 + k) * (2 * (n' + 1)) ≤ t := by omega
                by_cases hlt2 : t < (n' + 1 + k + 1) * (2 * (n' + 1))
                · have hlt2' : t < (n' + 1 + k) * (2 * (n' + 1)) + 2 * (n' + 1) := by rwa [Nat.succ_mul] at hlt2
                  rw [List.getElem_append_left (by simp only [List.length_append, hlen1, List.length_ofFn]; omega),
                    List.getElem_append_right (by omega), List.getElem_ofFn]
                  have hwEq : t / (2 * (n' + 1)) = n' + 1 + k := by
                    have hge : n' + 1 + k ≤ t / (2 * (n' + 1)) := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (n' + 1))).mpr hge1
                    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * (n' + 1))).mpr hlt2
                    omega
                  have hoff : t % (2 * (n' + 1)) = t - (n' + 1 + k) * (2 * (n' + 1)) := by
                    have := Nat.div_add_mod t (2 * (n' + 1)); rw [hwEq, Nat.mul_comm] at this; omega
                  simp only [hlen1, ← hoff]
                  simp only [tblOf, List.getElem_ofFn, hpos, ↓reduceDIte, hwEq,
                    show n' + 1 + k < n' + 1 + (k + 1) by omega, circuitPrefixPolarity, Nat.lt_irrefl]
                  by_cases hev : t % (2 * (n' + 1)) % 2 = 0 <;>
                    (simp only [hev, ↓reduceIte];
                      (try simp only [show t % (2 * (n' + 1)) % 2 = 1 by omega, decide_true, ↓reduceIte]);
                      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and];
                      constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩ <;> (
                        have hu1 : 2 * u.val < 2 * (n' + 1 + k) := by omega
                        have hu2 : 2 * u.val + 1 < 2 * (n' + 1 + k) := by omega
                        have hmd : t % (2 * (n' + 1)) < 2 * (n' + 1) := Nat.mod_lt _ (by omega)
                        have htu1 : u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2) < (n' + 1 + g) * (2 * (n' + 1)) := by
                          have := Nat.mul_le_mul_right (2 * (n' + 1)) (show u.val + 1 ≤ n' + 1 + g by omega); rw [Nat.succ_mul] at this; omega
                        have htu2 : u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2) + 1 < (n' + 1 + g) * (2 * (n' + 1)) := by
                          have := Nat.mul_le_mul_right (2 * (n' + 1)) (show u.val + 1 ≤ n' + 1 + g by omega); rw [Nat.succ_mul] at this; omega
                        have hd1 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2)) / (2 * (n' + 1)) = u.val := by
                          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
                        have hm1 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2)) % (2 * (n' + 1)) = 2 * (t % (2 * (n' + 1)) / 2) := by
                          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                        have hd2 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2) + 1) / (2 * (n' + 1)) = u.val := by
                          rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
                        have hm2 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2) + 1) % (2 * (n' + 1)) = 2 * (t % (2 * (n' + 1)) / 2) + 1 := by
                          rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                        have hgp1 : (gPolLst[2 * u.val]?.getD false) = (formulaPolarity false (C.gate ⟨k, hk⟩) u).1 := by
                          simp [gPolLst, hu1]
                        have hgn1 : (gPolLst[2 * u.val + 1]?.getD false) = (formulaPolarity false (C.gate ⟨k, hk⟩) u).2 := by
                          simp [gPolLst, hu2, show (2 * u.val + 1) / 2 = u.val by omega]
                        have hev2 : (u.val * (2 * (n' + 1))) % 2 = 0 := by rw [Nat.mul_left_comm]; exact Nat.mul_mod_right 2 _
                        have hmod0 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2)) % 2 = 0 := by omega
                        have hmod1 : (u.val * (2 * (n' + 1)) + 2 * (t % (2 * (n' + 1)) / 2) + 1) % 2 ≠ 0 := by omega
                        simpa [hgp1, hgn1, List.getElem?_eq_getElem, htu1, htu2, hd1, hm1, hd2, hm2,
                          hmod0, hmod1,
                          show (2 * (t % (2 * (n' + 1)) / 2) + 1) / 2 = t % (2 * (n' + 1)) / 2 by omega,
                          u.isLt] using hu))
                · have hge2 : (n' + 1 + k) * (2 * (n' + 1)) + 2 * (n' + 1) ≤ t :=
                    (Nat.succ_mul (n' + 1 + k) (2 * (n' + 1))).symm.trans_le (Nat.le_of_not_lt hlt2)
                  rw [List.getElem_append_right (by simp only [List.length_append, hlen1, List.length_ofFn]; omega), List.getElem_drop]
                  have heqIdx : (n' + 1 + k + 1) * (2 * (n' + 1)) +
                      (t - ((n' + 1 + k) * (2 * (n' + 1)) + 2 * (n' + 1))) = t := by
                    have hsm : (n' + 1 + k + 1) * (2 * (n' + 1)) = (n' + 1 + k) * (2 * (n' + 1)) + 2 * (n' + 1) :=
                      Nat.succ_mul (n' + 1 + k) (2 * (n' + 1))
                    omega
                  simp only [List.length_append, hlen1, List.length_ofFn, heqIdx]
                  simp only [tblOf, List.getElem_ofFn, hpos, ↓reduceDIte]
                  have hge : ¬ t / (2 * (n' + 1)) < n' + 1 + (k + 1) := by
                    have hge2' : (n' + 1 + k + 1) * (2 * (n' + 1)) ≤ t := Nat.le_of_not_lt hlt2
                    have : n' + 1 + k + 1 ≤ t / (2 * (n' + 1)) := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * (n' + 1))).mpr hge2'
                    omega
                  simp [hge, show ¬ t / (2 * (n' + 1)) < n' + 1 + k by omega]
        simp only [show k < g from hk, decide_true, ↓reduceIte, Fin.val_cast]
        dsimp only at htblEq
        let rhs0 := unary n ++ (unary g ++ (unary k ++ (unary (tailOf k (Nat.le_of_succ_le hk)).length ++
          (tailOf k (Nat.le_of_succ_le hk) ++ tblOf k (Nat.le_of_succ_le hk)))))
        refine (congrArg (fun x =>
          if (packCirc n g (k + 1) (tailOf (k + 1) hk) x).length ≤ rhs0.length
          then packCirc n g (k + 1) (tailOf (k + 1) hk) x else rhs0) ?_).trans (ite_eq_left ?_)
        · refine Eq.trans ?_ htblEq
          congr 2
          apply List.ext_getElem (by simp)
          intro t _ _
          simp only [List.getElem_ofFn]
          apply decide_eq_decide.mpr
          constructor <;> rintro ⟨u, hu'⟩
          · exact ⟨⟨u.val, by simpa only [(hu n _).1, (hu n _).2, (hu g _).1, (hu g _).2, (hu k _).1, (hu k _).2, hup.1, List.take_left, List.drop_left] using u.isLt⟩, hu'⟩
          · exact ⟨⟨u.val, by simpa only [(hu n _).1, (hu n _).2, (hu g _).1, (hu g _).2, (hu k _).1, (hu k _).2, hup.1, List.take_left, List.drop_left] using u.isLt⟩, hu'⟩
        · dsimp only [rhs0]
          have hlen3 := encodeFormula_three_le (C.gate ⟨k, hk⟩)
          rw [htailSplit]; simp [packCirc, unary_length, tblOf]; omega
    have hinitTbl : (List.ofFn fun t : Fin ((n + g) * (2 * n)) =>
        if 0 < n then decide (t.val / (2 * n) < n ∧ t.val % (2 * n) = 2 * (t.val / (2 * n))) else false) =
        tblOf 0 (Nat.zero_le g) := by
      apply List.ext_getElem
      · simp [tblOf]
      · intro t ht _
        cases n with
        | zero => simp at ht
        | succ n' =>
          simp only [List.getElem_ofFn, tblOf, Nat.zero_lt_succ, ↓reduceIte, ↓reduceDIte, Nat.add_zero]
          by_cases hw : t / (2 * (n' + 1)) < n' + 1
          · simp only [hw, ↓reduceDIte, true_and, circuitPrefixPolarity, Fin.ext_iff]
            have hq_iff : t % (2 * (n' + 1)) = 2 * (t / (2 * (n' + 1))) ↔
                t % (2 * (n' + 1)) % 2 = 0 ∧ t / (2 * (n' + 1)) = t % (2 * (n' + 1)) / 2 := by
              generalize t / (2 * (n' + 1)) = qv
              generalize t % (2 * (n' + 1)) = rv
              omega
            rw [show decide (t % (2 * (n' + 1)) = 2 * (t / (2 * (n' + 1)))) =
                decide (t % (2 * (n' + 1)) % 2 = 0 ∧ t / (2 * (n' + 1)) = t % (2 * (n' + 1)) / 2) from
                decide_eq_decide.mpr hq_iff]
            by_cases hev : t % (2 * (n' + 1)) % 2 = 0 <;>
              by_cases hqr : t / (2 * (n' + 1)) = t % (2 * (n' + 1)) / 2 <;>
              simp [hev, hqr]
          · simp [hw]
    have hgatesEq : encodeFields (fun i => encodeFormula (C.gate i)) = tailOf 0 (Nat.zero_le g) := by
      simp only [encodeFields, tailOf, g, Nat.sub_zero]
      apply List.flatMap_congr; intro i _
      exact congrArg (fun idx => encodeFormula (C.gate idx)) (Fin.ext (Nat.zero_add i.val).symm)
    have hu := fun (a : Nat) (b : List Bool) => readUnary_some_vals (readUnary_encode a b)
    have hec : encodeCircuit C = unary g ++ (unary C.output.val ++ encodeFields (fun i => encodeFormula (C.gate i))) := by
      simp [encodeCircuit, g, List.append_assoc]
    have hr := hrun g le_rfl
    have hp : packCirc n g g (tailOf g le_rfl) (tblOf g le_rfl) =
        unary n ++ (unary g ++ (unary g ++ (unary (tailOf g le_rfl).length ++ (tailOf g le_rfl ++ tblOf g le_rfl)))) := by
      simp [packCirc, List.append_assoc]
    dsimp only [evalOutRow]
    rw [hec, (hu g _).1, (hu g _).2, (hu C.output.val _).1, (hu C.output.val _).2,
      show (List.ofFn fun t : Fin ((n + g) * (2 * n)) =>
        if 0 < n then decide (t.val / (2 * n) < n ∧ t.val % (2 * n) = 2 * (t.val / (2 * n))) else false) =
        tblOf 0 (Nat.zero_le g) from hinitTbl, hgatesEq, hr, hp,
      (hu n _).1, (hu n _).2, (hu g _).1, (hu g _).2, (hu g _).1, (hu g _).2,
      (hu (tailOf g le_rfl).length _).1, (hu (tailOf g le_rfl).length _).2, List.drop_left]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, tblOf, List.length_ofFn]
      have := Nat.mul_le_mul_right (2 * n) (show C.output.val + 1 ≤ n + g from C.output.isLt)
      rw [Nat.succ_mul] at this; omega
    · intro t _ ht2
      cases n with
      | zero => simp at ht2
      | succ n' =>
        have ht : t < 2 * (n' + 1) := by simpa only [List.length_ofFn] using ht2
        have hd : (C.output.val * (2 * (n' + 1)) + t) / (2 * (n' + 1)) = C.output.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht]; omega
        have hm : (C.output.val * (2 * (n' + 1)) + t) % (2 * (n' + 1)) = t := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
        have hcLt : C.output.val < n' + 1 + g := C.output.isLt
        simp only [List.getElem_take, List.getElem_drop, tblOf, List.getElem_ofFn,
          Nat.zero_lt_succ, ↓reduceDIte, hd, hm, hcLt, Fin.eta, circuitPolarity]
        rfl
  have hevalOut_writes : ∀ {A : Type} {s : A → List Bool} {n : A → Nat} {c : A → List Bool},
      Counts s n → Writes s c → Writes s (fun a => evalOutRow (n a) (c a)) := by
    intro A s n c hn hc
    have hg := hc.ones
    have hr0 := hc.drop (hg.add (Counts.constant s 1))
    have hout := hr0.ones
    have hgates := hr0.drop (hout.add (Counts.constant s 1))
    have h2n := (Counts.constant s 2).mul hn
    have hinitLen := (hn.add hg).mul h2n
    have hinit : Writes s (fun a =>
        let g := (indexOnes.apply false (c a)).length
        List.ofFn fun t : Fin ((n a + g) * (2 * n a)) =>
          if 0 < n a then decide (t.val / (2 * n a) < n a ∧ t.val % (2 * n a) = 2 * (t.val / (2 * n a))) else false) := by
      let initLen (a : A) := (n a + (indexOnes.apply false (c a)).length) * (2 * n a)
      have ct := Counts.column s initLen
      have r2n := h2n.row initLen
      have rn := hn.row initLen
      have cw := ct.div r2n
      have coff := ct.mod r2n
      have hbody : Tests (rowInput s initLen) (fun z =>
          if 0 < n z.1 then decide (z.2.val / (2 * n z.1) < n z.1 ∧ z.2.val % (2 * n z.1) = 2 * (z.2.val / (2 * n z.1))) else false) :=
        (((Counts.constant _ 0).lt rn).cond ((cw.lt rn).and (coff.equal ((Counts.constant _ 2).mul cw))) (Tests.fixed _ false)).same fun z => by
          simp [Bool.decide_and]
      exact Writes.digits (hinitLen : Counts s initLen) _ hbody
    have hst0 := ((((hn.unary.append hg.unary).append (Writes.fixed s (unary 0))).append hgates.length.unary).append hgates).append hinit
    have hres := Writes.iterate hg (fun a k => circuitPolStep^[k] (packCirc (n a) _ 0 _ _))
      hst0 ((Writes.input _).map circuitPolStep_computes |>.eq fun _ => (Function.iterate_succ_apply' _ _ _).symm)
      (fun _ _ _ => by rw [Function.iterate_succ_apply']; exact circuitPolStep_len _)
    have hrn := hres.ones
    have hrr0 := hres.drop (hrn.add (Counts.constant s 1))
    have hrg := hrr0.ones
    have hrr1 := hrr0.drop (hrg.add (Counts.constant s 1))
    have hrk := hrr1.ones
    have hrr2 := hrr1.drop (hrk.add (Counts.constant s 1))
    have hrrl := hrr2.ones
    have htbl := (hrr2.drop (hrrl.add (Counts.constant s 1))).drop hrrl
    exact (htbl.drop (hout.mul h2n)).take h2n
  let idW := Writes.input (id : List Bool → List Bool)
  have hval := isValidRawSystem_tests idW
  let good (w : List Bool) := (RawSystem.decode w).isSome = true
  suffices h : Writes id syntacticGraphBits from let ⟨G, hG⟩ := h; ⟨G, funext hG⟩
  refine Writes.decideCases (p := good) (hval.same fun w => by simp [good]) ?_
    ((Writes.fixed _ []).eq fun w => by
      have hn : RawSystem.decode w.1 = none := Option.not_isSome_iff_eq_none.mp (by simpa [good] using w.2)
      simp [syntacticGraphBits, hn])
  let sub : Subtype good → List Bool := Subtype.val
  let FOf (w : Subtype good) := (RawSystem.decode w.1).get w.2
  have hFw : Writes sub (fun w => (FOf w).encode) :=
    (idW.reindex sub).eq fun w => rawSystem_decode_exact (Option.some_get w.2).symm
  obtain ⟨hq, hwb, hcs⟩ := rawSystem_params_writes hFw
  let q2 (w : Subtype good) := (FOf w).q * (FOf w).q
  have col := Counts.column sub q2
  have rq := hq.row q2
  have rwb := hwb.row q2
  have rcs := hcs.row q2
  have ci := col.div rq
  have cj := col.mod rq
  have hlt := cj.lt ci
  have hcBits := nthFrameWord_writes rcs ci
  have hrow := hevalOut_writes (ci.add rwb) hcBits
  have mkSide (isNeg : Bool) : Tests (rowInput sub q2) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      if h : ij.2.val < ij.1.val then
        if isNeg then (syntacticSigns (FOf z.1)).negative ij.1 ⟨ij.2.val, h⟩
        else (syntacticSigns (FOf z.1)).positive ij.1 ⟨ij.2.val, h⟩
      else false) := by
    have hidx := ((Counts.constant _ 2).mul cj).add (Counts.constant _ (if isNeg then 1 else 0))
    refine (hlt.and (hrow.bit hidx)).same fun z => ?_
    have h1 : (finProdFinEquiv.symm z.2).1.val = z.2.val / (FOf z.1).q := rfl
    have h2 : (finProdFinEquiv.symm z.2).2.val = z.2.val % (FOf z.1).q := rfl
    by_cases hj : (finProdFinEquiv.symm z.2).2.val < (finProdFinEquiv.symm z.2).1.val
    · have hiLt : z.2.val / (FOf z.1).q < (FOf z.1).q := (finProdFinEquiv.symm z.2).1.isLt
      let i1 : Fin (FOf z.1).q := ⟨z.2.val / (FOf z.1).q, hiLt⟩
      have hiEq : i1 = (finProdFinEquiv.symm z.2).1 := Fin.ext rfl
      have hnth : nthFrameWord (frameWords (List.ofFn fun j => encodeCircuit ((FOf z.1).verify j)))
          (z.2.val / (FOf z.1).q) = encodeCircuit ((FOf z.1).verify i1) := by
        rw [nthFrameWord_eq _ (by simp [hiLt]), List.getElem_ofFn]
      have hji : z.2.val % (FOf z.1).q < z.2.val / (FOf z.1).q := by omega
      simp only [hj, hji, decide_true, Bool.true_and, ↓reduceDIte, syntacticSigns]
      rw [hnth]
      have hev := hevalOut_spec ((FOf z.1).verify i1)
      dsimp only [i1] at hev
      rw [hev]
      cases isNeg with
      | false =>
        have hk0 : 2 * (z.2.val % (FOf z.1).q) < 2 * (z.2.val / (FOf z.1).q + (FOf z.1).witnessBits) := by omega
        simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, List.getElem?_ofFn, hk0, ↓reduceDIte,
          Option.getD_some, show (2 * (z.2.val % (FOf z.1).q)) % 2 = 0 by omega,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        rfl
      | true =>
        have hk1 : 2 * (z.2.val % (FOf z.1).q) + 1 < 2 * (z.2.val / (FOf z.1).q + (FOf z.1).witnessBits) := by omega
        simp only [↓reduceIte, List.getElem?_ofFn, hk1, ↓reduceDIte, Option.getD_some,
          show ¬ (2 * (z.2.val % (FOf z.1).q) + 1) % 2 = 0 by omega,
          show (2 * (z.2.val % (FOf z.1).q) + 1) / 2 = z.2.val % (FOf z.1).q by omega]
        rfl
    · simp only [hj, show ¬ z.2.val % (FOf z.1).q < z.2.val / (FOf z.1).q by omega,
        decide_false, Bool.false_and, ↓reduceDIte]
  exact (encodeSigns_writes hq (fun w => syntacticSigns (FOf w)) (mkSide false) (mkSide true)).eq fun w => by
    have hdec : RawSystem.decode w.1 = some (FOf w) := (Option.some_get w.2).symm
    simp [syntacticGraphBits, hdec]

/-- §E.7.2: `syntacticGraphBits` is computable in deterministic polynomial time. -/
theorem syntacticGraphBits_computes : Computes syntacticGraphBits :=
  syntacticGraphBits_computes_aux

theorem syntactic_parity_example :
    (syntacticSigns syntacticExampleRaw).positive ⟨1, by decide⟩ ⟨0, by decide⟩ = true ∧
    (syntacticSigns syntacticExampleRaw).negative ⟨1, by decide⟩ ⟨0, by decide⟩ = true ∧
    minSignGraph syntacticExampleRaw.system = (emptySigns 2).graph ∧
    syntacticExampleTransformer.Sound syntacticExampleRaw (emptySigns 2) ⟨1, by decide⟩ := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have hall : ∀ i p, syntacticExampleRaw.system i p := by
      intro i p; fin_cases i
      · exact ⟨fun _ => false, rfl⟩
      · refine ⟨fun _ => p ⟨0, by decide⟩, ?_⟩
        simp [syntacticExampleRaw, BooleanCircuit.eval_ofFormula, UnboundedFormula.eval_agree,
          UnboundedFormula.eval_input, Fin.append, Fin.addCases]
    apply subDAG_antisymm (minSignGraph_le fun i _ _ _ _ => hall i _)
      ⟨fun _ _ h => Bool.noConfusion h, fun _ _ h => Bool.noConfusion h⟩
  · intro p q' α β w _ _ _ _
    simp [WitnessTransformer.eval, WitnessTransformer.packInput, syntacticExampleTransformer,
      syntacticExampleRaw, BooleanCircuit.eval_projection, BooleanCircuit.eval_ofFormula,
      UnboundedFormula.eval_agree, UnboundedFormula.eval_input, Fin.append, Fin.addCases]

theorem witnessTransformer_sound_imp_relValid (F : RawSystem) (G : Signs F.q)
    (h : ∀ i : Fin F.q, ∃ T : WitnessTransformer F.q F.witnessBits i, T.Sound F G i) :
    RelativeValid G.graph F.system := by
  intro i x y hx hy hle ⟨w, hw⟩
  obtain ⟨T, hT⟩ := h i
  obtain ⟨α, hα⟩ := (certifiedBefore_witness_iff F i (history x i)).mp ⟨x, hx, rfl⟩
  obtain ⟨β, hβ⟩ := (certifiedBefore_witness_iff F i (history y i)).mp ⟨y, hy, rfl⟩
  let α' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩
  let β' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩
  exact ⟨T.eval (history x i) (history y i) α' β' w, hT _ _ α' β' w hα hβ hle hw⟩

private theorem decodeBits_length {arity k : Nat} {ws : List (List Bool)}
    {cs : Fin k → BooleanCircuit arity} (h : WitnessTransformer.decodeBits arity k ws = some cs) :
    ws.length = k ∧ ∀ b : Fin k, ws[b.val]? = some (encodeCircuit (cs b)) := by
  induction k generalizing ws with
  | zero =>
    cases ws with
    | nil => exact ⟨rfl, fun b => b.elim0⟩
    | cons _ _ => simp [WitnessTransformer.decodeBits] at h
  | succ k ih =>
    cases ws with
    | nil => simp [WitnessTransformer.decodeBits] at h
    | cons c ws' =>
      simp only [WitnessTransformer.decodeBits, bind] at h
      cases hrc : readCircuit arity c with
      | none => rw [hrc] at h; cases h
      | some p =>
        obtain ⟨hd, tl⟩ := p; rw [hrc, Option.bind_some] at h
        by_cases hemp : tl.isEmpty
        · rw [ite_eq_left hemp] at h
          cases hdb : WitnessTransformer.decodeBits arity k ws' with
          | none => rw [hdb] at h; cases h
          | some cs' =>
            rw [hdb, Option.bind_some] at h
            simp only [pure, Pure.pure, Option.some.injEq] at h
            subst h
            obtain ⟨hl, hg⟩ := ih hdb
            have htl : tl = [] := List.isEmpty_iff.mp hemp
            subst htl
            have hcE : c = encodeCircuit hd := readCircuit_exact_eq hrc
            refine ⟨by simp [hl], fun b => ?_⟩
            cases b using Fin.cases with
            | zero => simpa using hcE
            | succ b => simpa using hg b
        · rw [ite_eq_right hemp] at h; cases h

private theorem decodeBits_isSome_iff (arity k : Nat) (ws : List (List Bool)) :
    (WitnessTransformer.decodeBits arity k ws).isSome = true ↔
      ws.length = k ∧ ∀ b : Fin k, ∃ C : BooleanCircuit arity, ws[b.val]?.getD [] = encodeCircuit C := by
  constructor
  · intro h
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hl, hg⟩ := decodeBits_length hcs
    exact ⟨hl, fun b => ⟨cs b, by rw [hg b]; rfl⟩⟩
  · rintro ⟨hl, hall⟩
    induction k generalizing ws with
    | zero => cases ws with | nil => rfl | cons _ _ => simp at hl
    | succ k ih =>
      cases ws with
      | nil => simp at hl
      | cons c ws' =>
        obtain ⟨hd, hhd⟩ := hall 0
        have hcE : c = encodeCircuit hd := by simpa using hhd
        have hrc : readCircuit arity c = some (hd, []) := by rw [hcE]; simpa using readCircuit_encode hd []
        have htl := ih ws' (by simp at hl; omega) (fun b => hall b.succ)
        obtain ⟨cs', hcs'⟩ := Option.isSome_iff_exists.mp htl
        simp [WitnessTransformer.decodeBits, bind, hrc, hcs', pure, Pure.pure]

private theorem decodeTransformerQuery_spec {bits : List Bool} {F : RawSystem} {G : Signs F.q}
    {i : Fin F.q} {T : WitnessTransformer F.q F.witnessBits i}
    (h : decodeTransformerQuery bits = some ⟨F, G, i, T⟩) :
    ∃ gBits : List Bool,
      bits = frame (frame F.encode gBits) (unary i.val ++ T.encode) ∧
      gBits.length = 2 * (F.q * F.q) ∧
      G = ThresholdEncoding.readSigns F.q gBits ∧
      F.q ≤ bits.length ∧ F.witnessBits ≤ bits.length := by
  unfold decodeTransformerQuery at h; simp only [bind] at h
  cases hu0 : readUnary bits with
  | none => rw [hu0] at h; cases h
  | some p0 =>
    obtain ⟨l, r0⟩ := p0; rw [hu0, Option.bind_some] at h
    split_ifs at h with hle
    · cases hG : decodeGraphInstance (r0.take l) with
      | none => rw [hG] at h; cases h
      | some inst =>
        obtain ⟨F', G'⟩ := inst; rw [hG, Option.bind_some] at h
        cases hu1 : readUnary (r0.drop l) with
        | none => rw [hu1] at h; cases h
        | some p1 =>
          obtain ⟨iv, tb⟩ := p1; rw [hu1, Option.bind_some] at h
          split_ifs at h with hi
          · cases hT : WitnessTransformer.decode F'.q F'.witnessBits ⟨iv, hi⟩ tb with
            | none => rw [hT] at h; cases h
            | some T' =>
              rw [hT, Option.bind_some, Option.some.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨rfl, hr1⟩ := h
              obtain ⟨rfl, hr2⟩ := Sigma.mk.inj (eq_of_heq hr1)
              obtain ⟨rfl, hTeq⟩ := Sigma.mk.inj (eq_of_heq hr2)
              obtain rfl := eq_of_heq hTeq
              obtain ⟨gBits, hfg, hgl, hGe⟩ := decodeGraphInstance_spec hG
              have htbE : tb = T'.encode := by
                simp only [WitnessTransformer.decode, bind] at hT
                cases hws : readFrameWords tb with
                | none => rw [hws] at hT; cases hT
                | some ws =>
                  rw [hws, Option.bind_some] at hT
                  cases hdb : WitnessTransformer.decodeBits _ _ ws with
                  | none => rw [hdb] at hT; cases hT
                  | some cs =>
                    rw [hdb, Option.bind_some] at hT
                    simp only [pure, Pure.pure, Option.some.injEq] at hT
                    subst hT
                    obtain ⟨hwl, hwg⟩ := decodeBits_length hdb
                    rw [RawSATBatch.read_frame_exact hws, WitnessTransformer.encode]
                    congr 1; apply List.ext_getElem
                    · simp [hwl]
                    · intro b hb _
                      have hb' := hwg ⟨b, by omega⟩
                      rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hb'
                      simpa using hb'
              have hlE : l = (frame F'.encode gBits).length := by rw [← hfg, List.length_take, min_eq_left hle]
              have hbits : bits = frame (frame F'.encode gBits) (unary iv ++ T'.encode) := by
                rw [readUnary_prefix hu0, show r0 = r0.take l ++ r0.drop l from (List.take_append_drop l r0).symm,
                  hfg, readUnary_prefix hu1, ← htbE, hlE]; simp [frame, List.append_assoc]
              have hfl : F'.encode.length ≤ bits.length := by rw [hbits, frame, frame]; simp; omega
              exact ⟨gBits, hbits, hgl, hGe, (rawSystem_q_le_len F').trans hfl, (rawSystem_w_le_len F').trans hfl⟩

private theorem isValidTransformerQuery_tests {A : Type} {s code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (decodeTransformerQuery (code a)).isSome) := by
  let len := fun a => (indexOnes.apply false (code a)).length
  let r0 := fun a => (code a).drop (len a + 1)
  let fg := fun a => (r0 a).take (len a)
  let rest := fun a => (r0 a).drop (len a)
  let flen := fun a => (indexOnes.apply false (fg a)).length
  let fBits := fun a => ((fg a).drop (flen a + 1)).take (flen a)
  let q := fun a => (indexOnes.apply false (fBits a)).length
  let wb := fun a => (indexOnes.apply false ((fBits a).drop (q a + 1))).length
  let iv := fun a => (indexOnes.apply false (rest a)).length
  let tb := fun a => (rest a).drop (iv a + 1)
  have hu0 := hasUnary_tests hc
  have hlen : Counts s len := hc.ones
  have hr0 : Writes s r0 := hc.drop (hlen.add (Counts.constant s 1))
  have hfit := hlen.le hr0.length
  have hfg : Writes s fg := hr0.take hlen
  have hrest : Writes s rest := hr0.drop hlen
  have hfgOk := isValidGraphInstance_tests hfg
  have hflen : Counts s flen := hfg.ones
  have hfBits : Writes s fBits := (hfg.drop (hflen.add (Counts.constant s 1))).take hflen
  have hq : Counts s q := hfBits.ones
  have hwb : Counts s wb := (hfBits.drop (hq.add (Counts.constant s 1))).ones
  have hu1 := hasUnary_tests hrest
  have hiv : Counts s iv := hrest.ones
  have htb : Writes s tb := hrest.drop (hiv.add (Counts.constant s 1))
  have hfw := isValidFrameWords_tests htb
  have hcnt := htb.ones.equal hwb
  have harity := hiv.add (hiv.add ((hiv.mul hwb).add ((hiv.mul hwb).add hwb)))
  have hall := Tests.every hwb (fun a b =>
      decide ((EvalCircuitTM.spec (unary (transformerArity (iv a) (wb a)) ++
        List.replicate (transformerArity (iv a) (wb a)) false ++ nthFrameWord (tb a) b.val)).length = 1))
    (validCircuit_tests (harity.row wb) (nthFrameWord_writes (htb.row wb) (Counts.column s wb)))
  refine (hu0.and (hfit.and (hfgOk.and (hu1.and ((hiv.lt hq).and (hfw.and (hcnt.and hall))))))).same fun a =>
    Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, decodeTransformerQuery, bind]
  cases hr : readUnary (code a) with
  | none => simp
  | some p0 =>
    obtain ⟨l, r0v⟩ := p0; obtain ⟨hl, hr0e⟩ := readUnary_some_vals hr
    have hfg' : fg a = r0v.take l := by dsimp [fg, r0, len]; rw [hl, hr0e]
    have hrst' : rest a = r0v.drop l := by dsimp [rest, r0, len]; rw [hl, hr0e]
    simp only [Option.isSome_some, true_and, Option.bind_some, show len a = l from hl,
      show r0 a = r0v by dsimp [r0, len]; rw [hl, hr0e]]
    split_ifs with hle
    · simp only [hle, true_and, hfg']
      cases hG : decodeGraphInstance (r0v.take l) with
      | none => simp
      | some inst =>
        obtain ⟨F, G⟩ := inst; obtain ⟨gBits, hgb, _, _⟩ := decodeGraphInstance_spec hG
        have hfE : fBits a = F.encode := by
          dsimp [fBits, flen]; rw [hfg', hgb, frame, List.append_assoc, first_ones,
            List.length_replicate, List.drop_left' (unary_length _), List.take_left]
        have hq' : q a = F.q := by dsimp [q]; rw [hfE, RawSystem.encode, List.append_assoc, first_ones, List.length_replicate]
        have hwb' : wb a = F.witnessBits := by
          dsimp [wb]
          have hfe : F.encode = unary F.q ++ (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i))) := by
            simp [RawSystem.encode, List.append_assoc]
          have h1 := readUnary_some_vals (readUnary_encode F.q (unary F.witnessBits ++ frameWords (List.ofFn fun i => encodeCircuit (F.verify i))))
          have h2 := readUnary_some_vals (readUnary_encode F.witnessBits (frameWords (List.ofFn fun i => encodeCircuit (F.verify i))))
          rw [hfE, hq', hfe, h1.2, h2.1]
        simp only [Option.isSome_some, true_and, Option.bind_some, hq', hwb', hrst']
        cases hu : readUnary (r0v.drop l) with
        | none => simp
        | some p1 =>
          obtain ⟨i, tbv⟩ := p1; obtain ⟨hi, htbe⟩ := readUnary_some_vals hu
          have hi' : iv a = i := by dsimp [iv]; rw [hrst', hi]
          have htb' : tb a = tbv := by dsimp [tb]; rw [hrst', hi', htbe]
          simp only [Option.isSome_some, true_and, Option.bind_some, hi', htb']
          by_cases hlt : i < F.q
          · simp only [hlt, true_and, ↓reduceDIte, WitnessTransformer.decode]
            cases hws : readFrameWords tbv with
            | none => simp
            | some ws =>
              have hex := RawSATBatch.read_frame_exact hws
              have hones : (indexOnes.apply false tbv).length = ws.length := by
                rw [hex, frameWords]; exact (readUnary_some_vals (readUnary_encode ws.length _)).1
              simp only [Option.isSome_some, true_and, hones, bind, Option.bind_some, pure, Pure.pure]
              have hdbIs : ∀ o : Option (Fin F.witnessBits → BooleanCircuit (transformerArity i F.witnessBits)),
                  (Option.bind (Option.bind o fun cs => some ({ bit := cs } : WitnessTransformer F.q F.witnessBits ⟨i, hlt⟩))
                    fun t => some (⟨F, G, ⟨i, hlt⟩, t⟩ : Σ F : RawSystem, Σ G : Signs F.q, Σ i : Fin F.q, WitnessTransformer F.q F.witnessBits i)).isSome = o.isSome := by
                rintro (_ | _) <;> rfl
              rw [hdbIs]
              simp only [decodeBits_isSome_iff]
              constructor
              · rintro ⟨hlw, hall'⟩; refine ⟨hlw, fun b => ?_⟩
                have hall_b : decide ((EvalCircuitTM.spec (unary (transformerArity i F.witnessBits) ++
                    List.replicate (transformerArity i F.witnessBits) false ++ nthFrameWord tbv b.val)).length = 1) = true := by
                  simpa [hwb'] using hall' ⟨b.val, by omega⟩
                obtain ⟨C, hC⟩ := (validCircuit_spec (nthFrameWord tbv b.val)).mp hall_b
                rw [hex, nthFrameWord_eq b.val (by omega)] at hC
                exact ⟨C, by rw [List.getElem?_eq_getElem (by omega), Option.getD_some, readCircuit_exact_eq hC]⟩
              · rintro ⟨hlw, hall'⟩; refine ⟨hlw, fun b => ?_⟩
                obtain ⟨C, hC⟩ := hall' ⟨b.val, by omega⟩
                rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hC
                have hvc := (validCircuit_spec (nthFrameWord tbv b.val)).mpr
                  ⟨C, by rw [hex, nthFrameWord_eq b.val (by omega), hC]; simpa using readCircuit_encode C []⟩
                simpa [hwb'] using hvc
          · simp [hlt]
    · simp [hle]

/-- §E.7.2: Checking invalidity of an explicit witness transformer `(F, G, i, T)` is in `NP`
(equivalently, `WitnessTransformerValid` is in `coNP`). -/
theorem witnessTransformer_not_in_np : InNP (fun bits => ¬ WitnessTransformerValid bits) := by
  let pw : Polynomial Nat := X + (X + (X * X + (X * X + X)))
  let test (bits : List Bool) (u : Transcript (pw.eval bits.length)) : Bool :=
    match hdec : decodeTransformerQuery bits with
    | none => true
    | some ⟨F, G, i, T⟩ =>
      have hsp := decodeTransformerQuery_spec hdec
      let n := bits.length
      have hq : F.q ≤ n := hsp.choose_spec.2.2.2.1
      have hw : F.witnessBits ≤ n := hsp.choose_spec.2.2.2.2
      have hpw : pw.eval bits.length = n + (n + (n * n + (n * n + n))) := by simp [pw, n]
      let p : History i := fun k => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
      let q' : History i := fun k => u ⟨n + k.val, by have := k.isLt; have := i.isLt; omega⟩
      let α : Transcript (F.q * F.witnessBits) := fun k =>
        u ⟨2 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
      let β : Transcript (F.q * F.witnessBits) := fun k =>
        u ⟨2 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
      let w : Transcript F.witnessBits := fun k =>
        u ⟨2 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩
      let α' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩
      let β' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩
      @decide (WitnessTransformer.prefixCertified F i p α') (Classical.propDecidable _) &&
      @decide (WitnessTransformer.prefixCertified F i q' β') (Classical.propDecidable _) &&
      @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
      (F.verify i).eval (Fin.append p w) &&
      !((F.verify i).eval (Fin.append q' (T.eval p q' α' β' w)))
  have htest_none : ∀ {bits u}, decodeTransformerQuery bits = none → test bits u = true := by
    intro bits u hn; dsimp only [test]; split
    · rfl
    · rename_i _ h'; rw [hn] at h'; cases h'
  have htest_some : ∀ {bits u F G i T} (hd : decodeTransformerQuery bits = some ⟨F, G, i, T⟩),
      test bits u =
        (have hsp := decodeTransformerQuery_spec hd
         let n := bits.length
         have hq : F.q ≤ n := hsp.choose_spec.2.2.2.1
         have hw : F.witnessBits ≤ n := hsp.choose_spec.2.2.2.2
         have hpw : pw.eval bits.length = n + (n + (n * n + (n * n + n))) := by simp [pw, n]
         let p : History i := fun k => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩
         let q' : History i := fun k => u ⟨n + k.val, by have := k.isLt; have := i.isLt; omega⟩
         let α : Transcript (F.q * F.witnessBits) := fun k =>
           u ⟨2 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
         let β : Transcript (F.q * F.witnessBits) := fun k =>
           u ⟨2 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
         let w : Transcript F.witnessBits := fun k =>
           u ⟨2 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩
         let α' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩
         let β' : Fin i.val → Transcript F.witnessBits := fun j => AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩
         @decide (WitnessTransformer.prefixCertified F i p α') (Classical.propDecidable _) &&
         @decide (WitnessTransformer.prefixCertified F i q' β') (Classical.propDecidable _) &&
         @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
         (F.verify i).eval (Fin.append p w) &&
         !((F.verify i).eval (Fin.append q' (T.eval p q' α' β' w)))) := by
    intro bits u F G i T hd; dsimp only [test]; split
    · rename_i h'; rw [hd] at h'; cases h'
    · rename_i F' G' i' T' h'; rw [hd] at h'; cases Option.some.inj h'; rfl
  have ht : Tests (fun a : (Σ bits : List Bool, Transcript (pw.eval bits.length)) => beforeInput a.1 a.2)
      (fun a => test a.1 a.2) := by
    let D := Σ bits : List Bool, Transcript (pw.eval bits.length)
    let src := fun a : D => beforeInput a.1 a.2
    obtain ⟨hb, hu⟩ := read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2) (Writes.input src)
    let good (a : D) := (decodeTransformerQuery a.1).isSome = true
    refine Writes.decideCases (p := good) ((isValidTransformerQuery_tests hb).same fun a => by simp [good]) ?_
      ((Tests.fixed _ true).same fun a =>
        (htest_none (Option.not_isSome_iff_eq_none.mp (by simpa [good] using a.2))).symm)
    let sub : Subtype good → D := Subtype.val
    have hsb : Writes (fun a => src (sub a)) (fun a => a.1.1) := hb.reindex sub
    have hsu : Writes (fun a => src (sub a)) (fun a => List.ofFn a.1.2) := hu.reindex sub
    let entry (a : Subtype good) := (decodeTransformerQuery a.1.1).get a.2
    have hget0 (a : Subtype good) : decodeTransformerQuery a.1.1 = some (entry a) := (Option.some_get a.2).symm
    let gBitsOf (a : Subtype good) := Classical.choose (decodeTransformerQuery_spec (hget0 a))
    have hgSpec (a : Subtype good) := Classical.choose_spec (decodeTransformerQuery_spec (hget0 a))
    have hqLe (a : Subtype good) : (entry a).1.q ≤ a.1.1.length := (hgSpec a).2.2.2.1
    have hwLe (a : Subtype good) : (entry a).1.witnessBits ≤ a.1.1.length := (hgSpec a).2.2.2.2
    obtain ⟨hfg, hiT⟩ := read_frame (w := fun a => frame (entry a).1.encode (gBitsOf a))
      (r := fun a => unary (entry a).2.2.1.val ++ (entry a).2.2.2.encode) (hsb.eq fun a => (hgSpec a).1)
    obtain ⟨hF, hgW⟩ := read_frame hfg
    obtain ⟨hi, hTW⟩ := Writes.splitUnary (n := fun a => (entry a).2.2.1.val) hiT
    obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
    let pOf (a : Subtype good) : History (entry a).2.2.1 := fun k =>
      a.1.2 ⟨k.val, by have := hqLe a; have := k.isLt; have := (entry a).2.2.1.isLt; simp [pw]; omega⟩
    let qOf (a : Subtype good) : History (entry a).2.2.1 := fun k =>
      a.1.2 ⟨a.1.1.length + k.val, by have := hqLe a; have := k.isLt; have := (entry a).2.2.1.isLt; simp [pw]; omega⟩
    let αOf (a : Subtype good) : Transcript ((entry a).1.q * (entry a).1.witnessBits) := fun k =>
      a.1.2 ⟨2 * a.1.1.length + k.val, by have := Nat.mul_le_mul (hqLe a) (hwLe a); have := k.isLt; simp [pw]; omega⟩
    let βOf (a : Subtype good) : Transcript ((entry a).1.q * (entry a).1.witnessBits) := fun k =>
      a.1.2 ⟨2 * a.1.1.length + a.1.1.length * a.1.1.length + k.val, by have := Nat.mul_le_mul (hqLe a) (hwLe a); have := k.isLt; simp [pw]; omega⟩
    let wOf (a : Subtype good) : Transcript (entry a).1.witnessBits := fun k =>
      a.1.2 ⟨2 * a.1.1.length + 2 * (a.1.1.length * a.1.1.length) + k.val, by have := hwLe a; have := k.isLt; simp [pw]; omega⟩
    have hn := hsb.length
    have hn2 := hn.mul hn
    have hpW : Writes _ (fun a => List.ofFn (pOf a)) := (hsu.take hi).eq fun a => by
      apply List.ext_getElem <;> simp [pOf, pw]
      have := hqLe a; have := (entry a).2.2.1.isLt; omega
    have hqW : Writes _ (fun a => List.ofFn (qOf a)) := ((hsu.drop hn).take hi).eq fun a => by
      apply List.ext_getElem <;> simp [qOf, pw]
      have := hqLe a; have := (entry a).2.2.1.isLt; omega
    have hαW : Writes _ (fun a => List.ofFn (αOf a)) := ((hsu.drop ((Counts.constant _ 2).mul hn)).take (hq.mul hwb)).eq fun a => by
      apply List.ext_getElem <;> simp [αOf, pw]
      have := Nat.mul_le_mul (hqLe a) (hwLe a); omega
    have hβW : Writes _ (fun a => List.ofFn (βOf a)) :=
      ((hsu.drop (((Counts.constant _ 2).mul hn).add hn2)).take (hq.mul hwb)).eq fun a => by
        apply List.ext_getElem <;> simp [βOf, pw]
        have := Nat.mul_le_mul (hqLe a) (hwLe a); omega
    have hwW : Writes _ (fun a => List.ofFn (wOf a)) :=
      ((hsu.drop (((Counts.constant _ 2).mul hn).add ((Counts.constant _ 2).mul hn2))).take hwb).eq fun a => by
        apply List.ext_getElem <;> simp [wOf, pw]
        have := hwLe a; omega
    -- First `i * wb` bits of `αOf` equal the flattened `α'`.
    have hαFlatW : Writes _ (fun a => List.ofFn (fun s : Fin ((entry a).2.2.1.val * (entry a).1.witnessBits) =>
        AdaptiveSATBlocks.readTable (αOf a) ⟨(finProdFinEquiv.symm s).1.val, (finProdFinEquiv.symm s).1.isLt.trans (entry a).2.2.1.isLt⟩
          (finProdFinEquiv.symm s).2)) :=
      (hαW.take (hi.mul hwb)).eq fun a => by
        apply List.ext_getElem
        · simp [Nat.mul_le_mul_right _ (entry a).2.2.1.isLt.le]
        · intro k _ _; simp [AdaptiveSATBlocks.readTable, finProdFinEquiv]
          congr 1; ext; dsimp; rw [Nat.add_comm, Nat.div_add_mod]
    have hβFlatW : Writes _ (fun a => List.ofFn (fun s : Fin ((entry a).2.2.1.val * (entry a).1.witnessBits) =>
        AdaptiveSATBlocks.readTable (βOf a) ⟨(finProdFinEquiv.symm s).1.val, (finProdFinEquiv.symm s).1.isLt.trans (entry a).2.2.1.isLt⟩
          (finProdFinEquiv.symm s).2)) :=
      (hβW.take (hi.mul hwb)).eq fun a => by
        apply List.ext_getElem
        · simp [Nat.mul_le_mul_right _ (entry a).2.2.1.isLt.le]
        · intro k _ _; simp [AdaptiveSATBlocks.readTable, finProdFinEquiv]
          congr 1; ext; dsimp; rw [Nat.add_comm, Nat.div_add_mod]
    let packed (a : Subtype good) :=
      WitnessTransformer.packInput (pOf a) (qOf a)
        (fun j => AdaptiveSATBlocks.readTable (αOf a) ⟨j.val, j.isLt.trans (entry a).2.2.1.isLt⟩)
        (fun j => AdaptiveSATBlocks.readTable (βOf a) ⟨j.val, j.isLt.trans (entry a).2.2.1.isLt⟩)
        (wOf a)
    have hpackW : Writes _ (fun a => List.ofFn (packed a)) :=
      (hpW.append (hqW.append (hαFlatW.append (hβFlatW.append hwW)))).eq fun a => by
        simp [packed, WitnessTransformer.packInput]
    have harity := hi.add (hi.add ((hi.mul hwb).add ((hi.mul hwb).add hwb)))
    let wOut (a : Subtype good) :=
      (entry a).2.2.2.eval (pOf a) (qOf a)
        (fun j => AdaptiveSATBlocks.readTable (αOf a) ⟨j.val, j.isLt.trans (entry a).2.2.1.isLt⟩)
        (fun j => AdaptiveSATBlocks.readTable (βOf a) ⟨j.val, j.isLt.trans (entry a).2.2.1.isLt⟩)
        (wOf a)
    have hwOutW : Writes (fun a => src (sub a)) (fun a => List.ofFn (wOut a)) := by
      have hTbit := nthFrameWord_writes (hTW.row (fun a => (entry a).1.witnessBits))
        (Counts.column _ (fun a => (entry a).1.witnessBits))
      exact Writes.digits hwb wOut ((evalCircuit_tests (harity.row _) (hpackW.row _) hTbit).same fun z => by
        have hnth : nthFrameWord (entry z.1).2.2.2.encode z.2.val = encodeCircuit ((entry z.1).2.2.2.bit z.2) := by
          rw [WitnessTransformer.encode, nthFrameWord_eq z.2.val (by simp), List.getElem_ofFn]
        rw [hnth, show readCircuit _ (encodeCircuit ((entry z.1).2.2.2.bit z.2)) = some ((entry z.1).2.2.2.bit z.2, []) by
          simpa using readCircuit_encode ((entry z.1).2.2.2.bit z.2) []]
        rfl)
    have hc1 := prefixCertified_checks hF (fun a => (entry a).2.2.1) hi pOf hpW αOf hαW
    have hc2 := prefixCertified_checks hF (fun a => (entry a).2.2.1) hi qOf hqW βOf hβW
    have hle := localLE_raw_checks hq hgW (fun a => (entry a).2.2.1) hi pOf qOf hpW hqW
    have ev1 := evalRawVerify_tests hF (fun a => (entry a).2.2.1) hi pOf hpW wOf hwW
    have ev2 := evalRawVerify_tests hF (fun a => (entry a).2.2.1) hi qOf hqW wOut hwOutW
    refine ((((hc1.and hc2).and hle).and ev1.isTrue).and ev2.not.isTrue).same fun a => Bool.eq_iff_iff.mpr ?_
    have hGe : (entry a).2.1 = ThresholdEncoding.readSigns (entry a).1.q (gBitsOf a) := (hgSpec a).2.2.1
    have hloc : LocalLE (ThresholdEncoding.readSigns (entry a).1.q (gBitsOf a)).graph (entry a).2.2.1 (pOf a) (qOf a) ↔
        LocalLE (entry a).2.1.graph (entry a).2.2.1 (pOf a) (qOf a) :=
      iff_of_eq (congrArg (fun G : Signs (entry a).1.q => LocalLE G.graph (entry a).2.2.1 (pOf a) (qOf a)) hGe.symm)
    dsimp only; rw [htest_some (u := a.1.2) (hget0 a)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [WitnessTransformer.prefixCertified, pOf, qOf, αOf, βOf, wOf, wOut, entry, Option.get] at hloc ⊢
    exact and_congr_left' (and_congr_left' (and_congr_right' hloc))
  convert UniformTwo.np_of_tests pw test ht using 1
  funext bits; apply propext
  cases hdec : decodeTransformerQuery bits with
  | none => simp [WitnessTransformerValid, hdec, htest_none hdec]
  | some inst =>
    obtain ⟨F, G, i, T⟩ := inst
    obtain ⟨_, _, _, _, hq, hw⟩ := decodeTransformerQuery_spec hdec
    let n := bits.length
    have hpw : pw.eval bits.length = n + (n + (n * n + (n * n + n))) := by simp [pw, n]
    have hqm : F.q * F.witnessBits ≤ n * n := Nat.mul_le_mul hq hw
    simp only [WitnessTransformerValid, hdec, Option.some.injEq, exists_eq_left', WitnessTransformer.Sound,
      not_forall]
    constructor
    · rintro ⟨p, q', α', β', w, h1, h2, h3, h4, h5⟩
      let α : Transcript (F.q * F.witnessBits) := fun s =>
        let jb := finProdFinEquiv.symm s
        if hj : jb.1.val < i.val then α' ⟨jb.1.val, hj⟩ jb.2 else false
      let β : Transcript (F.q * F.witnessBits) := fun s =>
        let jb := finProdFinEquiv.symm s
        if hj : jb.1.val < i.val then β' ⟨jb.1.val, hj⟩ jb.2 else false
      let u : Transcript (pw.eval bits.length) := fun s =>
        if hs1 : s.val < i.val then p ⟨s.val, hs1⟩
        else if hs2 : n ≤ s.val ∧ s.val - n < i.val then q' ⟨s.val - n, hs2.2⟩
        else if hs3 : 2 * n ≤ s.val ∧ s.val - 2 * n < F.q * F.witnessBits then α ⟨s.val - 2 * n, hs3.2⟩
        else if hs4 : 2 * n + n * n ≤ s.val ∧ s.val - (2 * n + n * n) < F.q * F.witnessBits then β ⟨s.val - (2 * n + n * n), hs4.2⟩
        else if hs5 : 2 * n + 2 * (n * n) ≤ s.val ∧ s.val - (2 * n + 2 * (n * n)) < F.witnessBits then w ⟨s.val - (2 * n + 2 * (n * n)), hs5.2⟩
        else false
      have hpE : (fun k : Fin i.val => u ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) = p :=
        funext fun k => by simp [u, k.isLt]
      have hqE : (fun k : Fin i.val => u ⟨n + k.val, by have := k.isLt; have := i.isLt; omega⟩) = q' :=
        funext fun k => by simp [u, show ¬ n + k.val < i.val by have := i.isLt; omega, k.isLt]
      have hαE : (fun k : Fin (F.q * F.witnessBits) => u ⟨2 * n + k.val, by have := k.isLt; omega⟩) = α :=
        funext fun k => by simp [u, show ¬ 2 * n + k.val < i.val by have := i.isLt; omega,
          show ¬ (n ≤ 2 * n + k.val ∧ 2 * n + k.val - n < i.val) by have := i.isLt; omega, k.isLt]
      have hβE : (fun k : Fin (F.q * F.witnessBits) => u ⟨2 * n + n * n + k.val, by have := k.isLt; omega⟩) = β :=
        funext fun k => by simp [u, show ¬ 2 * n + n * n + k.val < i.val by have := i.isLt; omega,
          show ¬ (n ≤ 2 * n + n * n + k.val ∧ 2 * n + n * n + k.val - n < i.val) by have := i.isLt; omega,
          show ¬ (2 * n ≤ 2 * n + n * n + k.val ∧ 2 * n + n * n + k.val - 2 * n < F.q * F.witnessBits) by omega, k.isLt]
      have hwE : (fun k : Fin F.witnessBits => u ⟨2 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩) = w :=
        funext fun k => by simp [u, show ¬ 2 * n + 2 * (n * n) + k.val < i.val by have := i.isLt; omega,
          show ¬ (n ≤ 2 * n + 2 * (n * n) + k.val ∧ 2 * n + 2 * (n * n) + k.val - n < i.val) by have := i.isLt; omega,
          show ¬ (2 * n ≤ 2 * n + 2 * (n * n) + k.val ∧ 2 * n + 2 * (n * n) + k.val - 2 * n < F.q * F.witnessBits) by omega,
          show ¬ (2 * n + n * n ≤ 2 * n + 2 * (n * n) + k.val ∧ 2 * n + 2 * (n * n) + k.val - (2 * n + n * n) < F.q * F.witnessBits) by omega, k.isLt]
      have hαR : (fun j : Fin i.val => AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩) = α' :=
        funext fun j => funext fun b => by
          dsimp [AdaptiveSATBlocks.readTable, α]; rw [Equiv.symm_apply_apply]; simp [j.isLt]
      have hβR : (fun j : Fin i.val => AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩) = β' :=
        funext fun j => funext fun b => by
          dsimp [AdaptiveSATBlocks.readTable, β]; rw [Equiv.symm_apply_apply]; simp [j.isLt]
      refine ⟨u, ?_⟩
      rw [htest_some (u := u) hdec]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      have hgoal : ∀ (p0 q0 : History i) (a0 b0 : Transcript (F.q * F.witnessBits)) (w0 : Transcript F.witnessBits),
          p0 = p → q0 = q' → a0 = α → b0 = β → w0 = w →
          (((WitnessTransformer.prefixCertified F i p0 (fun j => AdaptiveSATBlocks.readTable a0 ⟨j.val, j.isLt.trans i.isLt⟩) ∧
             WitnessTransformer.prefixCertified F i q0 (fun j => AdaptiveSATBlocks.readTable b0 ⟨j.val, j.isLt.trans i.isLt⟩)) ∧
            LocalLE G.graph i p0 q0) ∧
           (F.verify i).eval (Fin.append p0 w0) = true) ∧
          (F.verify i).eval (Fin.append q0 (T.eval p0 q0
            (fun j => AdaptiveSATBlocks.readTable a0 ⟨j.val, j.isLt.trans i.isLt⟩)
            (fun j => AdaptiveSATBlocks.readTable b0 ⟨j.val, j.isLt.trans i.isLt⟩) w0)) = false := by
        rintro _ _ _ _ _ rfl rfl rfl rfl rfl
        rw [hαR, hβR]; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, Bool.eq_false_iff.mpr h5⟩
      exact hgoal _ _ _ _ _ hpE hqE hαE hβE hwE
    · rintro ⟨u, hu⟩
      rw [htest_some (u := u) hdec] at hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
      exact ⟨_, _, _, _, _, hu.1.1.1.1, hu.1.1.1.2, hu.1.1.2, hu.1.2, by simp [hu.2]⟩

theorem short_relValid_cert_collapse (h : InNP RelValid) :
    (∀ L : List Bool → Prop, InPiTwo L → InNP L) ∧
    (∀ L : List Bool → Prop, InNP L → InNP (fun w => ¬ L w)) := by
  have hpi : ∀ L : List Bool → Prop, InPiTwo L → InNP L :=
    fun L hL => inNP_of_manyOne (relValid_piTwo_hard hL) h
  refine ⟨hpi, fun L hL => hpi (fun w => ¬ L w) ?_⟩
  obtain ⟨G, hG⟩ := ((Writes.input (id : List Bool → List Bool)).drop
    ((Writes.input id).ones.add (Counts.constant id 1))).take (Writes.input id).ones
  refine ⟨fun u => L ((u.drop ((indexOnes.apply false u).length + 1)).take (indexOnes.apply false u).length),
    inPNP_of_manyOne ⟨G, fun u => by have := hG u; dsimp only [id] at this; rw [this]⟩ (UniformTwo.np_pnp hL),
    0, fun w => ?_⟩
  simp only [frame, List.append_assoc, first_ones, List.length_replicate,
    List.drop_left' (unary_length _), List.take_left, not_not]
  constructor
  · intro h; exact ⟨fun _ => false, h⟩
  · rintro ⟨_, h⟩; exact h

end NPOracle.SemanticGraph
