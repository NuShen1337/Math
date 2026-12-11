import Theoretical.Games.GameComplexityG1Model
import Theoretical.Games.TwoProverGame
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Hierarchy.Field.ResidueInterpolationTM
import Theoretical.Rank.GlobalRankEncoding
import Theoretical.Machines.BitOracle.BitWriterState
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Machines.BitOracle.BitPredicates
import Theoretical.Hierarchy.Toda.TodaUniform
import Theoretical.Machines.SAT.RawSATBatch

/-! Helper proofs for G1 (and reused by G3/G4/G5): `SuccinctGame` round-trip
encoding and `optimalCount`, token-stream formula wire remapping (`remapFormulaBits`),
`GateBank` evaluation/encoding/node-count lemmas, and small `BitEmit` combinators. -/

namespace NPOracle.GameComplexity

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier
open BitEmit TwoProverGame

/-! ### 1. Encoding round-trip and optimal count -/

theorem readFrame_frame (a b : List Bool) : readFrame (frame a b) = some (a, b) := by
  simp [readFrame, frame, List.append_assoc, readUnary_encode]

theorem decodeCircuitArray_encode {n k : Nat} (Cs : Fin k → BooleanCircuit n) :
    decodeCircuitArray n k (List.ofFn fun j => encodeCircuit (Cs j)) = some Cs := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, decodeCircuitArray, Option.some.injEq]
    funext i; exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, decodeCircuitArray]
    have h0 : readCircuit n (encodeCircuit (Cs 0)) = some (Cs 0, []) := by
      simpa using readCircuit_encode (Cs 0) []
    simp only [h0, bind, Option.bind_some, List.isEmpty_nil, ↓reduceIte,
      ih (fun j => Cs j.succ), Option.pure_def, Option.some.injEq]
    exact Fin.cons_self_tail Cs

theorem readGame_encodeGame (G : SuccinctGame) : readGame (encodeGame G) = some G := by
  have ha : readCircuit (G.r + G.a₁ + G.a₂) (encodeCircuit G.accept) = some (G.accept, []) := by
    simpa using readCircuit_encode G.accept []
  unfold readGame encodeGame
  simp only [List.append_assoc, readUnary_encode, bind, Option.bind_some, readFrame_frame,
    read_frame_words, decodeCircuitArray_encode, ha, List.isEmpty_nil, ↓reduceIte, Option.pure_def]

theorem SuccinctGame.optimalCount_eq {G : SuccinctGame} {M : Nat} (h : G.OptimalCount M) :
    G.optimalCount = M := by
  have huniq : ∀ m, G.toGame.OptimalCount m → m = M := fun m hm => by
    obtain ⟨sm, hsm⟩ := hm.1
    obtain ⟨sM, hsM⟩ := h.1
    exact Nat.le_antisymm (hsm ▸ h.2 sm) (hsM ▸ hm.2 sM)
  have hle : M ≤ 2 ^ G.r := by
    obtain ⟨s, hs⟩ := h.1
    rw [← hs]; unfold TwoProverGame.acceptedCount eventCount
    calc _ ≤ (Finset.univ : Finset (Fin (2 ^ G.r))).card := by
          exact @Finset.card_filter_le _ Finset.univ _ (fun _ => Classical.propDecidable _)
      _ = 2 ^ G.r := Fintype.card_fin _
  let xs := (List.range (2 ^ G.r + 1)).filter fun m =>
    @decide (G.toGame.OptimalCount m) (Classical.propDecidable _)
  have hmem : M ∈ xs := by
    simp only [xs, List.mem_filter, List.mem_range, Nat.lt_succ_of_le hle, true_and]
    exact @decide_eq_true _ (Classical.propDecidable _) h
  change xs.headD 0 = M
  cases hf : xs with
  | nil => simp [hf] at hmem
  | cons hd tl =>
    simp only [List.headD_cons]
    have hhd : hd ∈ xs := hf ▸ List.mem_cons_self
    simp only [xs, List.mem_filter] at hhd
    exact huniq hd (@of_decide_eq_true _ (Classical.propDecidable _) hhd.2)

theorem SuccinctGame.optimalCount_spec (G : SuccinctGame) : G.OptimalCount G.optimalCount := by
  let _ : Nonempty (Transcript G.a₁) := ⟨zeroTranscript G.a₁⟩
  let _ : Nonempty (Transcript G.a₂) := ⟨zeroTranscript G.a₂⟩
  obtain ⟨M, hM⟩ := G.toGame.optimalCount_exists
  rwa [SuccinctGame.optimalCount_eq hM]

theorem SuccinctGame.value_mul_pow (G : SuccinctGame) :
    G.value * (2 ^ G.r : ℝ) = (G.optimalCount : ℝ) :=
  div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num))

/-! ### 2. Small `List.finRange` and `BitEmit` helpers -/

theorem finRange_add (a b : Nat) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_finRange]
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp [h]), List.getElem_map, List.getElem_finRange]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      apply Fin.ext; simp; omega

theorem prefixGates_add_le' {n t : Nat} (Ds : Fin t → BooleanCircuit n) (j : Fin t) :
    GateBank.prefixGates Ds j.val + (Ds j).gateCount ≤ GateBank.prefixGates Ds t := by
  unfold GateBank.prefixGates
  have hlen : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
  rw [hlen]
  have htake : (List.finRange t).take (j.val + 1) = (List.finRange t).take j.val ++ [j] := by
    rw [List.take_succ_eq_append_getElem (by simp)]; simp
  have hsplit := (List.take_append_drop (j.val + 1) (List.finRange t)).symm
  rw [htake] at hsplit; conv_rhs => rw [hsplit]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega

theorem encodeSigns_writes {A : Type} {s : A → List Bool} {q : A → Nat} (hq : Counts s q)
    (G : ∀ a, Signs (q a))
    (hpos : Tests (rowInput s (fun a => q a * q a)) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      if h : ij.2.val < ij.1.val then (G z.1).positive ij.1 ⟨ij.2.val, h⟩ else false))
    (hneg : Tests (rowInput s (fun a => q a * q a)) (fun z =>
      let ij := finProdFinEquiv.symm z.2
      if h : ij.2.val < ij.1.val then (G z.1).negative ij.1 ⟨ij.2.val, h⟩ else false)) :
    Writes s (fun a => encodeSigns (G a)) :=
  (Writes.digits (hq.mul hq) _ hpos).append (Writes.digits (hq.mul hq) _ hneg)

theorem frameWords_eq_unary_table (xs : List (List Bool)) :
    frameWords xs = unary xs.length ++ BitEmit.table xs := by
  simp [frameWords, BitEmit.table, frame]

theorem frameWords_nth {A : Type} {s : A → List Bool} {k : A → Nat} {xs : ∀ a, Fin (k a) → List Bool}
    (hfw : Writes s (fun a => frameWords (List.ofFn (xs a))))
    (i : ∀ a, Fin (k a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => xs a (i a)) := by
  have htbl := (Writes.splitUnary (n := k) (w := fun a => BitEmit.table (List.ofFn (xs a)))
    (hfw.eq fun a => by rw [frameWords_eq_unary_table, List.length_ofFn])).2
  exact htbl.lookupFn i hi

theorem encodeCircuit_gates {n : Nat} (C : BooleanCircuit n) :
    encodeCircuit C = unary C.gateCount ++ (unary C.output.val ++ encodeFields fun i => encodeFormula (C.gate i)) := by
  simp [encodeCircuit, List.append_assoc]

/-! ### 3. Token-stream formula wire remapping -/

private def remapFrom (f : Nat → Nat) (s : TokState) (code : List Bool) : List Bool :=
  let raw := tokenIsRaw.scan s code
  let start := tokenIsInputStart.scan s code
  (List.range code.length).flatMap fun t =>
    if start[t]?.getD false then unary (f (leadingOnes (code.drop t)))
    else if raw[t]?.getD false then [code[t]?.getD false]
    else []

private theorem leadingOnes_unary_append (k : Nat) (v : List Bool) :
    leadingOnes (unary k ++ v) = k := by
  simp [leadingOnes, first_ones]

private theorem remapFrom_cons (f : Nat → Nat) (s : TokState) (b : Bool) (u : List Bool) :
    remapFrom f s (b :: u) =
      (if s == .inUnaryStart then unary (f (leadingOnes (b :: u)))
       else if decide (s ≠ .inUnaryStart ∧ s ≠ .inUnaryCont) then [b]
       else []) ++ remapFrom f (tokStep s b) u := by
  unfold remapFrom
  have hr : tokenIsRaw.scan s (b :: u) =
      decide (s ≠ .inUnaryStart ∧ s ≠ .inUnaryCont) :: tokenIsRaw.scan (tokStep s b) u := rfl
  have hs : tokenIsInputStart.scan s (b :: u) =
      (s == .inUnaryStart) :: tokenIsInputStart.scan (tokStep s b) u := rfl
  rw [hr, hs]
  simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.drop_zero,
    List.drop_succ_cons]

private theorem remapFrom_skipUnary (f : Nat → Nat) (k : Nat) (v : List Bool) :
    remapFrom f .skipUnary (unary k ++ v) = unary k ++ remapFrom f .tag0 v := by
  induction k with
  | zero =>
    change remapFrom f .skipUnary (false :: v) = false :: remapFrom f .tag0 v
    rw [remapFrom_cons]; rfl
  | succ k ih =>
    change remapFrom f .skipUnary (true :: (unary k ++ v)) = true :: (unary k ++ remapFrom f .tag0 v)
    rw [remapFrom_cons]; exact congrArg (List.cons true) ih

private theorem remapFrom_inUnaryCont (f : Nat → Nat) (k : Nat) (v : List Bool) :
    remapFrom f .inUnaryCont (unary k ++ v) = remapFrom f .tag0 v := by
  induction k with
  | zero =>
    change remapFrom f .inUnaryCont (false :: v) = remapFrom f .tag0 v
    rw [remapFrom_cons]; rfl
  | succ k ih =>
    change remapFrom f .inUnaryCont (true :: (unary k ++ v)) = remapFrom f .tag0 v
    rw [remapFrom_cons]; exact ih

private theorem remapFrom_inUnaryStart (f : Nat → Nat) (k : Nat) (v : List Bool) :
    remapFrom f .inUnaryStart (unary k ++ v) = unary (f k) ++ remapFrom f .tag0 v := by
  cases k with
  | zero =>
    have h0 : unary 0 ++ v = false :: v := rfl
    rw [h0, remapFrom_cons, ← h0, leadingOnes_unary_append]; rfl
  | succ k =>
    have h0 : unary (k + 1) ++ v = true :: (unary k ++ v) := rfl
    rw [h0, remapFrom_cons, ← h0, leadingOnes_unary_append]
    exact congrArg (unary (f (k + 1)) ++ ·) (remapFrom_inUnaryCont f k v)

private theorem remapFrom_formula {m n : Nat} (f : Nat → Nat) (g : Fin n → Fin m)
    (hg : ∀ i, (g i).val = f i.val) (p : UnboundedFormula (Fin n)) (v : List Bool) :
    remapFrom f .tag0 (encodeFormula p ++ v) =
      encodeFormula (p.renameInputs g) ++ remapFrom f .tag0 v := by
  induction p generalizing v with
  | literal b =>
    change remapFrom f .tag0 (false :: false :: b :: v) = false :: false :: b :: remapFrom f .tag0 v
    rw [remapFrom_cons, remapFrom_cons, remapFrom_cons]; rfl
  | input i =>
    change remapFrom f .tag0 (false :: true :: false :: (unary i.val ++ v)) =
      false :: true :: false :: (unary (g i).val ++ remapFrom f .tag0 v)
    rw [remapFrom_cons, remapFrom_cons, remapFrom_cons, hg]
    exact congrArg (fun t => false :: true :: false :: t) (remapFrom_inUnaryStart f i.val v)
  | neg p ih =>
    change remapFrom f .tag0 (false :: true :: true :: (encodeFormula p ++ v)) =
      false :: true :: true :: (encodeFormula (p.renameInputs g) ++ remapFrom f .tag0 v)
    rw [remapFrom_cons, remapFrom_cons, remapFrom_cons]
    exact congrArg (fun t => false :: true :: true :: t) (ih v)
  | @all k args ih =>
    have hl : ∀ (xs : List (Fin k)), (∀ i ∈ xs, ∀ u,
        remapFrom f .tag0 (encodeFormula (args i) ++ u) =
          encodeFormula ((args i).renameInputs g) ++ remapFrom f .tag0 u) →
        remapFrom f .tag0 (xs.flatMap (fun i => encodeFormula (args i)) ++ v) =
          xs.flatMap (fun i => encodeFormula ((args i).renameInputs g)) ++ remapFrom f .tag0 v := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons i xs iht =>
        simp only [List.flatMap_cons, List.append_assoc]
        rw [hxs i List.mem_cons_self, iht (fun j hj => hxs j (List.mem_cons_of_mem _ hj))]
    simp only [encodeFormula, UnboundedFormula.renameInputs, List.append_assoc, List.cons_append, List.nil_append]
    rw [remapFrom_cons, remapFrom_cons, remapFrom_cons]
    refine congrArg (fun t => true :: false :: false :: t) ?_
    change remapFrom f .skipUnary (unary k ++ _) = _
    rw [remapFrom_skipUnary, hl _ (fun i _ u => ih i u)]
  | @any k args ih =>
    have hl : ∀ (xs : List (Fin k)), (∀ i ∈ xs, ∀ u,
        remapFrom f .tag0 (encodeFormula (args i) ++ u) =
          encodeFormula ((args i).renameInputs g) ++ remapFrom f .tag0 u) →
        remapFrom f .tag0 (xs.flatMap (fun i => encodeFormula (args i)) ++ v) =
          xs.flatMap (fun i => encodeFormula ((args i).renameInputs g)) ++ remapFrom f .tag0 v := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons i xs iht =>
        simp only [List.flatMap_cons, List.append_assoc]
        rw [hxs i List.mem_cons_self, iht (fun j hj => hxs j (List.mem_cons_of_mem _ hj))]
    simp only [encodeFormula, UnboundedFormula.renameInputs, List.append_assoc, List.cons_append, List.nil_append]
    rw [remapFrom_cons, remapFrom_cons, remapFrom_cons]
    refine congrArg (fun t => true :: false :: true :: t) ?_
    change remapFrom f .skipUnary (unary k ++ _) = _
    rw [remapFrom_skipUnary, hl _ (fun i _ u => ih i u)]

theorem remapFormulaBits_append_formulas {k : Nat} (m n : Fin k → Nat)
    (f : Nat → Nat) (g : ∀ i, Fin (n i) → Fin (m i)) (hg : ∀ i j, (g i j).val = f j.val)
    (ps : ∀ i, UnboundedFormula (Fin (n i))) :
    remapFormulaBits f (encodeFields fun i => encodeFormula (ps i)) =
      encodeFields fun i => encodeFormula ((ps i).renameInputs (g i)) := by
  have h : remapFrom f .tag0 (encodeFields (fun i => encodeFormula (ps i)) ++ []) =
      encodeFields (fun i => encodeFormula ((ps i).renameInputs (g i))) ++ remapFrom f .tag0 [] := by
    unfold encodeFields; generalize List.finRange k = xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [remapFrom_formula f (g i) (hg i), ih]
  rw [List.append_nil] at h
  have hempty : remapFrom f .tag0 [] = [] := rfl
  rw [hempty, List.append_nil] at h
  exact h

theorem remapFormulaBits_writes {A : Type} {s : A → List Bool} {code : A → List Bool}
    (hc : Writes s code) {f : A → Nat → Nat}
    (hf : Counts (indexedWord s) fun v => f v.1 v.2) :
    Writes s fun a => remapFormulaBits (f a) (code a) := by
  have hraw := hc.map (BitEmit.stream tokenIsRaw false)
  have hstart := hc.map (BitEmit.stream tokenIsInputStart false)
  let t := Counts.index s
  have hc' := hc.liftIndex
  have isS := hstart.liftIndex.bit t
  have isR := hraw.liftIndex.bit t
  have k : Counts (indexedWord s) (fun v => leadingOnes ((code v.1).drop v.2)) :=
    (hc'.drop t).ones
  have fk : Counts (indexedWord s) (fun v => f v.1 (leadingOnes ((code v.1).drop v.2))) :=
    hf.pull (fun v : A × Nat => (v.1, leadingOnes ((code v.1).drop v.2)))
      (k.unary.append (Writes.input s).liftIndex)
  have body := Writes.branch isS fk.unary (Writes.branch isR (hc'.bit t) (Writes.fixed _ []))
  exact Writes.loop hc.length (body.eq fun (_ : A × Nat) => rfl)

/-! ### 4. GateBank evaluation, encoding, and size -/

namespace GateBank

def Runs {m : Nat} (B : GateBank m) (x : Transcript m) (v : Transcript (m + B.gateCount)) : Prop :=
  (∀ i : Fin m, v (i.castAdd B.gateCount) = x i) ∧
    ∀ i : Fin B.gateCount, v (i.natAdd m) = (B.gate i).eval (fun j => v ⟨j.val, by omega⟩)

def eval {m : Nat} (B : GateBank m) (x : Transcript m) : Transcript (m + B.gateCount) :=
  match B with
  | ⟨0, _⟩ => x
  | ⟨g + 1, gate⟩ =>
    ({ gateCount := g + 1, gate := gate, output := ⟨0, by omega⟩ } : BooleanCircuit m).values
      x (g + 1) le_rfl

theorem eval_runs {m : Nat} (B : GateBank m) (x : Transcript m) : B.Runs x (B.eval x) := by
  rcases B with ⟨g, gate⟩
  cases g with
  | zero => exact ⟨fun _ => rfl, fun i => i.elim0⟩
  | succ g =>
    exact BooleanCircuit.values_run
      ({ gateCount := g + 1, gate := gate, output := ⟨0, by omega⟩ } : BooleanCircuit m) x

theorem eval_append_prefix {m n : Nat} (B : GateBank m) (wire : Fin n → Fin m)
    (D : BooleanCircuit n) (x : Transcript m) (k : Nat) (hk : k < m + B.gateCount) :
    (B.append wire D).eval x ⟨k, by dsimp [append]; omega⟩ = B.eval x ⟨k, hk⟩ := by
  have h1 := eval_runs (B.append wire D) x
  have h2 := eval_runs B x
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hm : k < m
    · exact (h1.1 ⟨k, hm⟩).trans (h2.1 ⟨k, hm⟩).symm
    · have hg : k - m < B.gateCount := by omega
      have e1 := h1.2 ⟨k - m, by dsimp [append]; omega⟩
      have e2 := h2.2 ⟨k - m, hg⟩
      have hk1 : (⟨k - m, by dsimp [append]; omega⟩ : Fin (B.append wire D).gateCount).natAdd m = ⟨k, by dsimp [append]; omega⟩ := Fin.ext (by simp; omega)
      have hk2 : (⟨k - m, hg⟩ : Fin B.gateCount).natAdd m = ⟨k, hk⟩ := Fin.ext (by simp; omega)
      rw [hk1] at e1; rw [hk2] at e2
      rw [e1, e2]
      have hgate : (B.append wire D).gate ⟨k - m, by dsimp [append]; omega⟩ = B.gate ⟨k - m, hg⟩ := by
        simp [append, hg]
      rw [hgate]
      congr 1; funext j
      exact ih j.val (by have := j.isLt; simp only [Fin.val_mk] at this; omega) (by have := j.isLt; simp only [Fin.val_mk] at this; omega)

theorem eval_append_sub {m n : Nat} (B : GateBank m) (wire : Fin n → Fin m)
    (D : BooleanCircuit n) (x : Transcript m) (j : Nat) (hj : j < n + D.gateCount) :
    (B.append wire D).eval x
      ⟨remapWireNat m n B.gateCount (fun t => if h : t < n then (wire ⟨t, h⟩).val else 0) j, by
        unfold remapWireNat; split
        · next h => simp only [dite_eq_left h]; have := (wire ⟨j, h⟩).isLt; omega
        · simp only [append]; omega⟩ =
      D.values (fun t => x (wire t)) D.gateCount le_rfl ⟨j, hj⟩ := by
  have h1 := eval_runs (B.append wire D) x
  have hD := BooleanCircuit.values_run D (fun t => x (wire t))
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hn : j < n
    · have e1 := h1.1 (wire ⟨j, hn⟩)
      have eD := hD.1 ⟨j, hn⟩
      simp only [remapWireNat, hn, ↓reduceIte, ↓reduceDIte]
      exact e1.trans eD.symm
    · have hd : j - n < D.gateCount := by omega
      have e1 := h1.2 ⟨B.gateCount + (j - n), by dsimp [append]; omega⟩
      have eD := hD.2 ⟨j - n, hd⟩
      have hjD : (⟨j - n, hd⟩ : Fin _).natAdd n = ⟨j, hj⟩ := Fin.ext (by simp; omega)
      rw [hjD] at eD
      simp only [remapWireNat, hn, ↓reduceIte]
      have hj1 : (⟨m + (B.gateCount + (j - n)), by dsimp [append]; omega⟩ : Fin (m + (B.append wire D).gateCount)) =
          (⟨B.gateCount + (j - n), by dsimp [append]; omega⟩ : Fin (B.append wire D).gateCount).natAdd m := rfl
      rw [hj1, e1, eD]
      have hnot : ¬ B.gateCount + (j - n) < B.gateCount := by omega
      have hsub : B.gateCount + (j - n) - B.gateCount = j - n := Nat.add_sub_cancel_left _ _
      simp only [append, hnot, ↓reduceDIte, UnboundedFormula.rename_inputs_eval]
      have hEvalEq : ∀ (k1 k2 : Nat) (hk1 : k1 < D.gateCount) (hk2 : k2 < D.gateCount)
          (v1 : Fin (n + k1) → Bool) (v2 : Fin (n + k2) → Bool),
          k1 = k2 → (∀ (a : Fin (n + k1)) (b : Fin (n + k2)), a.val = b.val → v1 a = v2 b) →
          (D.gate ⟨k1, hk1⟩).eval v1 = (D.gate ⟨k2, hk2⟩).eval v2 := by
        intro k1 k2 hk1 hk2 v1 v2 heq hv; subst heq; congr 1; funext a; exact hv a a rfl
      refine hEvalEq _ _ _ _ _ _ hsub fun a t hat => ?_
      have ht := ih t.val (by have := t.isLt; omega) (by have := t.isLt; omega)
      have hidx : (⟨(remapWireFin (base := B.gateCount) wire a).val, by
          have := (remapWireFin (base := B.gateCount) wire a).isLt; dsimp [append]; omega⟩ : Fin (m + (B.append wire D).gateCount)) =
          ⟨remapWireNat m n B.gateCount (fun u => if h : u < n then (wire ⟨u, h⟩).val else 0) t.val, by
            unfold remapWireNat; split
            · next h => simp only [dite_eq_left h]; have := (wire ⟨t.val, h⟩).isLt; dsimp [append]; omega
            · have := t.isLt; dsimp [append]; omega⟩ := by
        apply Fin.ext; unfold remapWireFin remapWireNat
        by_cases h : t.val < n
        · have ha : a.val < n := by omega
          simp only [ha, h, ↓reduceDIte, ↓reduceIte, show (⟨a.val, ha⟩ : Fin n) = ⟨t.val, h⟩ from Fin.ext hat]
        · have ha : ¬ a.val < n := by omega
          simp only [h, ↓reduceDIte, ↓reduceIte, hat]
      exact (congrArg ((B.append wire D).eval x) hidx).trans ht

theorem eval_pushOutput {m : Nat} (B : GateBank m)
    (f : UnboundedFormula (Fin (m + B.gateCount))) (x : Transcript m) :
    (B.pushOutput f).eval x = f.eval (B.eval x) := by
  have hC := BooleanCircuit.values_run (B.pushOutput f) x
  have hB := eval_runs B x
  have hpre : ∀ k (hk : k < m + B.gateCount),
      (B.pushOutput f).values x (B.pushOutput f).gateCount le_rfl ⟨k, by dsimp [pushOutput]; omega⟩ =
        B.eval x ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk; by_cases hm : k < m
      · exact (hC.1 ⟨k, hm⟩).trans (hB.1 ⟨k, hm⟩).symm
      · have hg : k - m < B.gateCount := by omega
        have eC := hC.2 ⟨k - m, by dsimp [pushOutput]; omega⟩
        have eB := hB.2 ⟨k - m, hg⟩
        have hkC : (⟨k - m, by dsimp [pushOutput]; omega⟩ : Fin (B.pushOutput f).gateCount).natAdd m = ⟨k, by dsimp [pushOutput]; omega⟩ := Fin.ext (by simp; omega)
        have hkB : (⟨k - m, hg⟩ : Fin B.gateCount).natAdd m = ⟨k, hk⟩ := Fin.ext (by simp; omega)
        rw [hkC] at eC; rw [hkB] at eB; rw [eC, eB]
        have hgate : (B.pushOutput f).gate ⟨k - m, by dsimp [pushOutput]; omega⟩ = B.gate ⟨k - m, hg⟩ := by
          simp [pushOutput, hg]
        rw [hgate]; congr 1; funext j
        exact ih j.val (by have := j.isLt; simp only [Fin.val_mk] at this; omega) (by have := j.isLt; simp only [Fin.val_mk] at this; omega)
  unfold BooleanCircuit.eval
  have elast := hC.2 ⟨B.gateCount, by dsimp [pushOutput]; omega⟩
  have hlast : (B.pushOutput f).output = (⟨B.gateCount, by dsimp [pushOutput]; omega⟩ : Fin _).natAdd m := rfl
  rw [hlast, elast]
  simp only [pushOutput, lt_irrefl, ↓reduceDIte, cast_eq]
  congr 1; funext j; exact hpre j.val j.isLt

theorem appendArray_gateCount' {m n t : Nat} (wire : Fin n → Fin m)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) :
    (appendArray wire B Ds).gateCount = B.gateCount + prefixGates Ds t := by
  induction t generalizing B with
  | zero => simp [appendArray, prefixGates]
  | succ t ih =>
    simp only [appendArray, append, ih, prefixGates]
    rw [List.take_of_length_le (show (List.finRange t).length ≤ t by simp),
      List.take_of_length_le (show (List.finRange (t + 1)).length ≤ t + 1 by simp),
      List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.map_map]
    change _ + (List.map (fun j : Fin t => (Ds j.castSucc).gateCount) _).sum + _ =
      _ + ((List.map (fun j : Fin t => (Ds j.castSucc).gateCount) _).sum + _)
    omega

theorem prefixGates_init {n t : Nat} (Ds : Fin (t + 1) → BooleanCircuit n) (k : Nat) (hk : k ≤ t) :
    prefixGates (Fin.init Ds) k = prefixGates Ds k := by
  unfold prefixGates
  rw [List.finRange_succ_last, List.take_append_of_le_length (by simp [hk])]
  have htm : ((List.finRange t).map Fin.castSucc).take k = ((List.finRange t).take k).map Fin.castSucc := by
    apply List.ext_getElem (by simp); intro i hi1 hi2; simp
  rw [htm, List.map_map]; rfl

theorem eval_appendArray_prefix {m n t : Nat} (wire : Fin n → Fin m)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) (x : Transcript m)
    (k : Nat) (hk : k < m + B.gateCount) :
    (appendArray wire B Ds).eval x ⟨k, by rw [appendArray_gateCount']; omega⟩ = B.eval x ⟨k, hk⟩ := by
  induction t generalizing B with
  | zero => rfl
  | succ t ih =>
    simp only [appendArray]
    have hlt : k < m + (appendArray wire B (Fin.init Ds)).gateCount := by rw [appendArray_gateCount']; omega
    exact (eval_append_prefix _ wire _ x k hlt).trans (ih B (Fin.init Ds) hk)

theorem eval_appendArray_sub {m n t : Nat} (wire : Fin n → Fin m)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) (x : Transcript m) (idx : Fin t) :
    (appendArray wire B Ds).eval x
      ⟨remapWireNat m n (B.gateCount + prefixGates Ds idx.val)
        (fun u => if h : u < n then (wire ⟨u, h⟩).val else 0) (Ds idx).output.val, by
        rw [appendArray_gateCount']; unfold remapWireNat; split
        · next h => simp only [dite_eq_left h]; have := (wire ⟨_, h⟩).isLt; omega
        · have := (Ds idx).output.isLt; have := prefixGates_add_le' Ds idx; omega⟩ =
      (Ds idx).eval (fun u => x (wire u)) := by
  induction t generalizing B with
  | zero => exact idx.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ ?_ idx
    · simp only [appendArray, Fin.val_last]
      have h := eval_append_sub (appendArray wire B (Fin.init Ds)) wire (Ds (Fin.last t)) x
        (Ds (Fin.last t)).output.val (Ds (Fin.last t)).output.isLt
      have hgc : (appendArray wire B (Fin.init Ds)).gateCount = B.gateCount + prefixGates Ds t := by
        rw [appendArray_gateCount', prefixGates_init Ds t le_rfl]
      exact (congrArg _ (Fin.ext (by simp [hgc]))).trans h
    · intro j
      simp only [appendArray, Fin.val_castSucc]
      have hlt : remapWireNat m n (B.gateCount + prefixGates Ds j.val)
          (fun u => if h : u < n then (wire ⟨u, h⟩).val else 0) (Ds j.castSucc).output.val <
          m + (appendArray wire B (Fin.init Ds)).gateCount := by
        rw [appendArray_gateCount', prefixGates_init Ds t le_rfl]
        unfold remapWireNat; split
        · next h => simp only [dite_eq_left h]; have := (wire ⟨_, h⟩).isLt; omega
        · have ho := (Fin.init Ds j).output.isLt
          have hp := prefixGates_add_le' (Fin.init Ds) j
          rw [prefixGates_init Ds j.val j.isLt.le, prefixGates_init Ds t le_rfl] at hp
          change (Ds j.castSucc).output.val < _ at ho; omega
      rw [eval_append_prefix _ wire _ x _ hlt]
      have his := ih B (Fin.init Ds) j
      have hpj := prefixGates_init Ds j.val j.isLt.le
      exact (congrArg _ (Fin.ext (by simp [hpj, Fin.init]))).trans his

theorem encode_empty (m : Nat) : (empty m).encode = [] := rfl

theorem encode_append {m n : Nat} (B : GateBank m) (wire : Fin n → Fin m)
    (wf : Nat → Nat) (hwf : ∀ i : Fin n, wf i.val = (wire i).val) (D : BooleanCircuit n) :
    (B.append wire D).encode =
      B.encode ++ remapFormulaBits (remapWireNat m n B.gateCount wf)
        (encodeFields fun i => encodeFormula (D.gate i)) := by
  unfold encode encodeFields
  let g' : Fin (B.gateCount + D.gateCount) → List Bool := fun i => encodeFormula ((B.append wire D).gate i)
  change (List.finRange (B.gateCount + D.gateCount)).flatMap g' = _
  rw [finRange_add, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  congr 1
  · congr 1; funext i; simp [g', append, i.isLt]
  · change _ = remapFormulaBits (remapWireNat m n B.gateCount wf) (encodeFields fun i => encodeFormula (D.gate i))
    rw [remapFormulaBits_append_formulas (m := fun i : Fin D.gateCount => m + (B.gateCount + i.val))
      (n := fun i : Fin D.gateCount => n + i.val)
      (f := remapWireNat m n B.gateCount wf)
      (g := fun _ => remapWireFin (base := B.gateCount) wire)
      (hg := fun _ j => by
        unfold remapWireFin remapWireNat; split
        · next h => exact (hwf ⟨j.val, h⟩).symm
        · rfl)]
    unfold encodeFields
    congr 1; funext i
    simp only [g', append, Fin.val_natAdd, show ¬ B.gateCount + i.val < B.gateCount by omega, ↓reduceDIte]
    have hEncEq : ∀ (k1 k2 w1 w2 : Nat) (hk1 : k1 < D.gateCount) (hk2 : k2 < D.gateCount)
        (f1 : Fin (n + k1) → Fin w1) (f2 : Fin (n + k2) → Fin w2),
        k1 = k2 → (∀ (a : Fin (n + k1)) (b : Fin (n + k2)), a.val = b.val → (f1 a).val = (f2 b).val) →
        encodeFormula ((D.gate ⟨k1, hk1⟩).renameInputs f1) = encodeFormula ((D.gate ⟨k2, hk2⟩).renameInputs f2) := by
      intro k1 k2 w1 w2 hk1 hk2 f1 f2 heq hf; subst heq
      induction D.gate ⟨k1, hk1⟩ with
      | literal _ => rfl
      | input x => simp [UnboundedFormula.renameInputs, encodeFormula, hf x x rfl]
      | neg _ ih => simp [UnboundedFormula.renameInputs, encodeFormula, ih]
      | all _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula]; congr 2; exact funext ih
      | any _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula]; congr 2; exact funext ih
    exact hEncEq _ _ _ _ _ _ _ _ (Nat.add_sub_cancel_left _ _) fun a b hab => by
      dsimp only [remapWireFin]; by_cases h : b.val < n
      · have ha : a.val < n := by omega
        simp only [ha, h, ↓reduceDIte, show (⟨a.val, ha⟩ : Fin n) = ⟨b.val, h⟩ from Fin.ext hab]
      · have ha : ¬ a.val < n := by omega
        simp only [h, ↓reduceDIte, hab]

theorem encode_appendArray {m n t : Nat} (wire : Fin n → Fin m)
    (wf : Nat → Nat) (hwf : ∀ i : Fin n, wf i.val = (wire i).val)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) :
    (appendArray wire B Ds).encode =
      B.encode ++ (List.finRange t).flatMap fun j =>
        remapFormulaBits (remapWireNat m n (B.gateCount + prefixGates Ds j.val) wf)
          (encodeFields fun i => encodeFormula ((Ds j).gate i)) := by
  induction t generalizing B with
  | zero => simp [appendArray]
  | succ t ih =>
    simp only [appendArray, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
      List.flatMap_singleton]
    rw [encode_append _ wire wf hwf, ih B (Fin.init Ds), appendArray_gateCount',
      prefixGates_init Ds t le_rfl, List.append_assoc]
    congr 2; congr 1
    funext j
    simp only [Fin.val_castSucc, prefixGates_init Ds j.val j.isLt.le]
    rfl

theorem encode_pushOutput {m : Nat} (B : GateBank m)
    (f : UnboundedFormula (Fin (m + B.gateCount))) :
    encodeCircuit (B.pushOutput f) =
      unary (B.gateCount + 1) ++ unary (m + B.gateCount) ++ B.encode ++ encodeFormula f := by
  simp only [encodeCircuit, pushOutput, Fin.val_last, encode, encodeFields, List.finRange_succ_last,
    List.flatMap_append, List.flatMap_map, List.flatMap_singleton, Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, cast_eq, List.append_assoc]
  congr 1; congr 1; congr 1
  apply List.flatMap_congr; intro i _; simp [i.isLt]

theorem nodes_append {m n : Nat} (B : GateBank m) (wire : Fin n → Fin m) (D : BooleanCircuit n) :
    (B.append wire D).nodes = B.nodes + D.formulaNodes := by
  unfold nodes total BooleanCircuit.formulaNodes
  let g' : Fin (B.gateCount + D.gateCount) → Nat := fun i => ((B.append wire D).gate i).size
  change ((List.finRange (B.gateCount + D.gateCount)).map g').sum = _
  rw [finRange_add, List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · congr 1; exact congrArg (List.map · _) (funext fun i => by simp [g', append, i.isLt])
  · congr 1; exact congrArg (List.map · _) (funext fun i => by
      simp only [Function.comp_apply, g', append, Fin.val_natAdd, show ¬ B.gateCount + i.val < B.gateCount by omega,
        ↓reduceDIte, UnboundedFormula.rename_inputs_size]
      exact congrArg (fun idx => (D.gate idx).size) (Fin.ext (Nat.add_sub_cancel_left _ _)))

theorem nodes_appendArray {m n t : Nat} (wire : Fin n → Fin m)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) :
    (appendArray wire B Ds).nodes = B.nodes + total (fun j => (Ds j).formulaNodes) := by
  induction t generalizing B with
  | zero => simp [appendArray, total]
  | succ t ih =>
    simp only [appendArray, nodes_append, ih, total, List.finRange_succ_last, List.map_append,
      List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    change _ + (List.map (fun j : Fin t => (Ds j.castSucc).formulaNodes) _).sum + _ =
      _ + ((List.map (fun j : Fin t => (Ds j.castSucc).formulaNodes) _).sum + _)
    omega

theorem formulaNodes_pushOutput {m : Nat} (B : GateBank m)
    (f : UnboundedFormula (Fin (m + B.gateCount))) :
    (B.pushOutput f).formulaNodes = B.nodes + f.size := by
  simp only [BooleanCircuit.formulaNodes, pushOutput, nodes, total, List.finRange_succ_last,
    List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton,
    Fin.val_last, lt_irrefl, ↓reduceDIte, cast_eq]
  congr 1; congr 1; apply List.map_congr_left; intro i _; simp [i.isLt]

end GateBank

end NPOracle.GameComplexity
