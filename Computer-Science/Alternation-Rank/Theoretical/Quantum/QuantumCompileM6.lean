import Theoretical.Quantum.QuantumCompileReplaceModel
import Theoretical.Quantum.QuantumCompileReplace
import Theoretical.Quantum.QuantumCompileUpper
import Theoretical.Machines.Core.ClockedLayerThreshold
import Theoretical.Machines.Core.ClockedVerifier
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Witness.HiddenWitnessOptimum
import Theoretical.Witness.UniformQuantumCircuit
import Theoretical.Witness.RelativePolynomial
import Mathlib.Computability.Primrec.List

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumReplace

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit
open UniformQuantumCircuit OrderedGramSDP OrderedWitness

section ThresholdVerifierCorrectness

private theorem clocked_accepts_lift {q cut sp : Nat} (O : Oracle) :
    ∀ (t : Nat) (st : ClockedLayerThreshold.State),
      ClockedVerifier.accepts (thresholdVerifierLibrary.step ()) O sp t (q, cut, st) ↔
        ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O sp t st
  | 0, st => by
    simp only [ClockedVerifier.accepts, thresholdVerifierLibrary]
    cases ClockedLayerThreshold.step q cut st <;> simp
  | t + 1, st => by
    simp only [ClockedVerifier.accepts, thresholdVerifierLibrary]
    cases ClockedLayerThreshold.step q cut st with
    | halt b => rfl
    | continueAt s => exact clocked_accepts_lift O t s
    | choose y n =>
      exact or_congr (clocked_accepts_lift O t y) (clocked_accepts_lift O t n)
    | ask w y n =>
      exact and_congr_right fun _ => by
        cases O w <;> exact clocked_accepts_lift O t _

private theorem clocked_traces_lift {q cut sp : Nat} :
    ∀ (t : Nat) (st : ClockedLayerThreshold.State),
      ClockedVerifier.traces (thresholdVerifierLibrary.step ()) sp t (q, cut, st) =
        ClockedVerifier.traces (ClockedLayerThreshold.step q cut) sp t st
  | 0, st => by
    simp only [ClockedVerifier.traces, thresholdVerifierLibrary]
    cases ClockedLayerThreshold.step q cut st with
    | halt b => cases b <;> rfl
    | continueAt _ => rfl
    | choose _ _ => rfl
    | ask _ _ _ => rfl
  | t + 1, st => by
    simp only [ClockedVerifier.traces, thresholdVerifierLibrary]
    cases ClockedLayerThreshold.step q cut st with
    | halt b => rfl
    | continueAt s => exact clocked_traces_lift t s
    | choose y n =>
      exact congrArg₂ (· ++ ·) (clocked_traces_lift t y) (clocked_traces_lift t n)
    | ask w y n =>
      dsimp only
      split
      · exact congrArg₂ (· ++ ·)
          (congrArg (List.map ((w, true) :: ·)) (clocked_traces_lift t y))
          (congrArg (List.map ((w, false) :: ·)) (clocked_traces_lift t n))
      · rfl

private theorem threshold_accepts_ge_marks (q cut sp : Nat) (hsp : 6 * q + 1 ≤ sp) (O : Oracle) :
    ∀ (rem t : Nat) (written : Word), written.length + rem = 4 * q → rem + 1 ≤ t →
      (ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O sp t (.guess rem written) ↔
        ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O (6 * q + 1) (rem + 1) (.guess rem written))
  | 0, t, written, hsize, ht => by
    cases t with
    | zero => omega
    | succ t' =>
      have hw : (ClockedLayerThreshold.markAddress q cut written).length ≤ 6 * q + 1 := by
        simp [ClockedLayerThreshold.markAddress]; omega
      have hw' : (ClockedLayerThreshold.markAddress q cut written).length ≤ sp := hw.trans hsp
      simp only [ClockedVerifier.accepts, ClockedLayerThreshold.step, hw, hw', true_and]
      cases O (ClockedLayerThreshold.markAddress q cut written) <;> cases t' <;>
        simp [ClockedVerifier.accepts, ClockedLayerThreshold.step]
  | rem + 1, t, written, hsize, ht => by
    cases t with
    | zero => omega
    | succ t' =>
      change (ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O sp t' (.guess rem (written ++ [true])) ∨
          ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O sp t' (.guess rem (written ++ [false]))) ↔
        (ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O (6 * q + 1) (rem + 1) (.guess rem (written ++ [true])) ∨
          ClockedVerifier.accepts (ClockedLayerThreshold.step q cut) O (6 * q + 1) (rem + 1) (.guess rem (written ++ [false])))
      exact or_congr
        (threshold_accepts_ge_marks q cut sp hsp O rem t' _ (by simp; omega) (by omega))
        (threshold_accepts_ge_marks q cut sp hsp O rem t' _ (by simp; omega) (by omega))

private theorem threshold_traces_ge_len (q cut sp : Nat) :
    ∀ (rem t : Nat) (written : Word) (tests : ClockedVerifier.Tests),
      tests ∈ ClockedVerifier.traces (ClockedLayerThreshold.step q cut) sp t (.guess rem written) →
      tests.length ≤ 1
  | 0, t, written, tests, hm => by
    cases t with
    | zero => simp [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm
    | succ t' =>
      simp only [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm
      split at hm
      · have hacc : ClockedVerifier.traces (ClockedLayerThreshold.step q cut) sp t' .accept = [[]] := by
          cases t' <;> simp [ClockedVerifier.traces, ClockedLayerThreshold.step]
        have hrej : ClockedVerifier.traces (ClockedLayerThreshold.step q cut) sp t' .reject = [] := by
          cases t' <;> simp [ClockedVerifier.traces, ClockedLayerThreshold.step]
        simp [hacc, hrej] at hm; subst hm; simp
      · simp at hm
  | rem + 1, t, written, tests, hm => by
    cases t with
    | zero => simp [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm
    | succ t' =>
      simp only [ClockedVerifier.traces, ClockedLayerThreshold.step, List.mem_append] at hm
      exact hm.elim (threshold_traces_ge_len q cut sp rem t' _ tests)
        (threshold_traces_ge_len q cut sp rem t' _ tests)

/-- Every accepting trace of `thresholdVerifierLibrary` on any input word and any address width
makes at most `1` positive base-oracle query (and runs in time `4n + 1`, space `6n + 1`). -/
theorem thresholdVerifierLibrary_at_most_one_test (n : Nat) (word : Word)
    (tests : ClockedVerifier.Tests)
    (hm : tests ∈ ClockedVerifier.traces (thresholdVerifierLibrary.step ())
      (thresholdVerifierLibrary.space () n) (thresholdVerifierLibrary.time () n)
      (thresholdVerifierLibrary.initial () word)) :
    tests.length ≤ 1 := by
  cases hru : ThresholdEncoding.readUnary word with
  | none =>
    have hm' : tests ∈ ClockedVerifier.traces (thresholdVerifierLibrary.step ()) (6 * n + 1) (4 * n + 1) (0, 0, .reject) := by
      simpa [thresholdVerifierLibrary, hru] using hm
    rw [clocked_traces_lift] at hm'
    simp [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm'
  | some pr =>
    rcases pr with ⟨q, bits⟩
    have hm' : tests ∈ ClockedVerifier.traces (thresholdVerifierLibrary.step ()) (6 * n + 1) (4 * n + 1)
        (q, ThresholdEncoding.readNat bits, ClockedLayerThreshold.initial q (ThresholdEncoding.readNat bits)) := by
      simpa [thresholdVerifierLibrary, hru] using hm
    rw [clocked_traces_lift] at hm'
    unfold ClockedLayerThreshold.initial at hm'
    split at hm'
    · simp [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm'; subst hm'; simp
    · split at hm'
      · exact threshold_traces_ge_len q (ThresholdEncoding.readNat bits) (6 * n + 1) (4 * q) (4 * n + 1) [] tests hm'
      · simp [ClockedVerifier.traces, ClockedLayerThreshold.step] at hm'

/-- Exact semantics of `thresholdVerifierLibrary` on unary-tagged inputs `unary q ++ bits`:
for every oracle `O` and every `n ≥ q`, it decides `layerThreshold q (readNat bits) O`. -/
theorem thresholdVerifierLibrary_answer (q n : Nat) (hqn : q ≤ n) (bits : Word) (O : Oracle) :
    (ClockedVerifier.query (thresholdVerifierLibrary.step ())
      (thresholdVerifierLibrary.time () n) (thresholdVerifierLibrary.space () n)
      (thresholdVerifierLibrary.initial () (ThresholdEncoding.unary q ++ bits))).answer O =
      layerThreshold q (ThresholdEncoding.readNat bits) O := by
  have hbase := ClockedLayerThreshold.query_answer q (ThresholdEncoding.readNat bits) O
  rw [← hbase]
  apply decide_eq_decide.mpr
  rw [ClockedVerifier.query_truth, ClockedLayerThreshold.query, ClockedVerifier.query_truth]
  change ClockedVerifier.accepts (thresholdVerifierLibrary.step ()) O (6 * n + 1) (4 * n + 1)
      (match ThresholdEncoding.readUnary (ThresholdEncoding.unary q ++ bits) with
       | none => (0, 0, .reject)
       | some (q, bits) => (q, ThresholdEncoding.readNat bits,
           ClockedLayerThreshold.initial q (ThresholdEncoding.readNat bits))) ↔ _
  simp only [ThresholdEncoding.readUnary_encode]
  rw [clocked_accepts_lift]
  set cut := ThresholdEncoding.readNat bits
  by_cases hz : cut = 0
  · simp [ClockedLayerThreshold.initial, hz, ClockedVerifier.accepts, ClockedLayerThreshold.step]
  by_cases hr : cut < 2 ^ q
  · simp only [ClockedLayerThreshold.initial, hz, ite_false, hr, ite_true]
    exact threshold_accepts_ge_marks q cut (6 * n + 1) (by omega) O (4 * q) (4 * n + 1) [] (by simp) (by omega)
  · simp [ClockedLayerThreshold.initial, hz, hr, ClockedVerifier.accepts, ClockedLayerThreshold.step]

private theorem decodeAddress_framed (q d : Nat) (srcBits : Bits d) (fb : Bits (frameAddressBits q d))
    (h1 : ∀ i : Fin (q + 1 + d), fb ⟨i.val, by unfold frameAddressBits; omega⟩ = true)
    (hz1 : fb ⟨q + 1 + d, by unfold frameAddressBits; omega⟩ = false)
    (h2 : ∀ i : Fin q, fb ⟨q + 2 + d + i.val, by unfold frameAddressBits; omega⟩ = true)
    (hz2 : fb ⟨2 * q + 2 + d, by unfold frameAddressBits; omega⟩ = false)
    (h3 : ∀ j : Fin d, fb ⟨2 * q + d + 3 + j.val, by unfold frameAddressBits; omega⟩ = srcBits j) :
    decodeAddress fb = ThresholdEncoding.unary q ++ List.ofFn srcBits := by
  have hlen_src : (List.ofFn srcBits).length = d := List.length_ofFn
  have hof : List.ofFn fb = ThresholdEncoding.unary (q + 1 + d) ++
      (ThresholdEncoding.unary q ++ List.ofFn srcBits) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_append, List.length_append, hlen_src]
      simp only [ThresholdEncoding.unary, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, frameAddressBits]; omega
    · intro i hi1 _
      simp only [List.getElem_ofFn, ThresholdEncoding.unary]
      have hl1 : (List.replicate (q + 1 + d) true ++ [false]).length = q + 2 + d := by simp; omega
      have hl2 : (List.replicate q true ++ [false]).length = q + 1 := by simp
      by_cases c1 : i < q + 1 + d
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
        exact h1 ⟨i, c1⟩
      · by_cases c2 : i = q + 1 + d
        · subst c2
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp)]
          simpa using hz1
        · rw [List.getElem_append_right (by omega)]
          simp only [hl1]
          by_cases c3 : i < 2 * q + 2 + d
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega),
              List.getElem_replicate]
            exact (congrArg fb (Fin.ext (by dsimp; omega))).trans (h2 ⟨i - (q + 2 + d), by omega⟩)
          · by_cases c4 : i = 2 * q + 2 + d
            · subst c4
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp; omega)]
              simpa [show 2 * q + 2 + d - (q + 2 + d) - q = 0 by omega] using hz2
            · rw [List.getElem_append_right (by omega)]
              simp only [hl2, List.getElem_ofFn]
              have hlt : i - (2 * q + d + 3) < d := by
                rw [List.length_ofFn, frameAddressBits] at hi1; omega
              have hidx1 : (⟨i, by simpa using hi1⟩ : Fin (frameAddressBits q d)) =
                  ⟨2 * q + d + 3 + (i - (2 * q + d + 3)), by unfold frameAddressBits; omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨i - (q + 2 + d) - (q + 1), by omega⟩ : Fin d) =
                  ⟨i - (2 * q + d + 3), hlt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx1, hidx2]
              exact h3 ⟨i - (2 * q + d + 3), hlt⟩
  unfold decodeAddress
  rw [hof, ThresholdEncoding.readUnary_encode]
  have hlen : (ThresholdEncoding.unary q ++ List.ofFn srcBits).length = q + 1 + d := by
    simp only [List.length_append, hlen_src, List.length_replicate, List.length_cons,
      List.length_nil, ThresholdEncoding.unary]
  dsimp only
  rw [min_eq_left (by unfold frameAddressBits; omega), List.take_of_length_le hlen.le]

private theorem layerThreshold_min_two_pow (q m : Nat) (O : Oracle) :
    layerThreshold q (min ((2 ^ q - 1) + 1) m) O = layerThreshold q m O := by
  have h2q : (2 ^ q - 1) + 1 = 2 ^ q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  rw [h2q]
  by_cases hm : m < 2 ^ q
  · rw [min_eq_right hm.le]
  · rw [min_eq_left (Nat.le_of_not_lt hm)]
    have hm0 : m ≠ 0 := by omega
    simp [layerThreshold, hm0, hm]

end ThresholdVerifierCorrectness

section FramingGadgets

private theorem map_mkX_actsAs {n m : Nat} (f : Fin m → Fin n) :
    ActsAs ((List.finRange m).map fun i => mkX (f i)) (fun _ => True)
      (condFlipList (List.finRange m) (fun _ _ => true) f) := by
  have hgen : ∀ (xs : List (Fin m)),
      ActsAs (xs.map fun i => mkX (f i)) (fun _ => True)
        (condFlipList xs (fun _ _ => true) f) := by
    intro xs; induction xs with
    | nil => exact actsAs_nil _
    | cons x rest ih =>
      simp only [List.map_cons]
      have hx := actsAs_mkX (f x) (fun _ => True) (fun _ _ => trivial)
      exact actsAs_congr (actsAs_append hx ih (fun _ _ => trivial)) (fun b _ => by
        unfold condFlipList; rfl)
  exact hgen (List.finRange m)

private theorem frameHeaderGates_spec (q d : Nat) {w : Nat}
    (dst : Fin (frameAddressBits q d) → Fin w) (hdst : Function.Injective dst) :
    (frameHeaderGates q d dst).length = 2 * q + d + 1 ∧
    UsesOnlyXHCNOT (frameHeaderGates q d dst) ∧
    ActsAs (frameHeaderGates q d dst) (fun _ => True)
      (fun b u =>
        if ∃ i : Fin (q + 1 + d), dst ⟨i.val, by unfold frameAddressBits; omega⟩ = u then !(b u)
        else if ∃ i : Fin q, dst ⟨q + 2 + d + i.val, by unfold frameAddressBits; omega⟩ = u then !(b u)
        else b u) := by
  let f1 : Fin (q + 1 + d) → Fin w := fun i => dst ⟨i.val, by unfold frameAddressBits; omega⟩
  let f2 : Fin q → Fin w := fun i => dst ⟨q + 2 + d + i.val, by unfold frameAddressBits; omega⟩
  have hf1 : Function.Injective f1 := fun i j h => by
    have := congrArg Fin.val (hdst h); dsimp at this; exact Fin.ext this
  have hf2 : Function.Injective f2 := fun i j h => by
    have := congrArg Fin.val (hdst h); dsimp at this; exact Fin.ext (by omega)
  have h12 : ∀ i j, f1 i ≠ f2 j := fun i j h => by
    have := congrArg Fin.val (hdst h); dsimp at this; have := i.isLt; omega
  have ha1 : ActsAs ((List.finRange (q + 1 + d)).map fun i => mkX (f1 i)) (fun _ => True)
      (fun b u => if ∃ i : Fin (q + 1 + d), f1 i = u then !(b u) else b u) :=
    actsAs_congr (map_mkX_actsAs f1) (fun b _ => funext fun u => by
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hf1 (fun _ _ _ => rfl)]
      by_cases h : ∃ i ∈ List.finRange (q + 1 + d), f1 i = u
      · rw [dite_eq_left h, ite_eq_left (⟨h.choose, h.choose_spec.2⟩ : ∃ i, f1 i = u), Bool.xor_true]
      · rw [dite_eq_right h, ite_eq_right (by rintro ⟨i, hi⟩; exact h ⟨i, List.mem_finRange i, hi⟩)])
  have ha2 : ActsAs ((List.finRange q).map fun i => mkX (f2 i)) (fun _ => True)
      (fun b u => if ∃ i : Fin q, f2 i = u then !(b u) else b u) :=
    actsAs_congr (map_mkX_actsAs f2) (fun b _ => funext fun u => by
      rw [condFlipList_spec _ (List.nodup_finRange _) _ _ hf2 (fun _ _ _ => rfl)]
      by_cases h : ∃ i ∈ List.finRange q, f2 i = u
      · rw [dite_eq_left h, ite_eq_left (⟨h.choose, h.choose_spec.2⟩ : ∃ i, f2 i = u), Bool.xor_true]
      · rw [dite_eq_right h, ite_eq_right (by rintro ⟨i, hi⟩; exact h ⟨i, List.mem_finRange i, hi⟩)])
  refine ⟨by simp [frameHeaderGates]; omega, ?_, ?_⟩
  · intro g hg; simp only [frameHeaderGates, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact .inl rfl
  · refine actsAs_congr (actsAs_append ha1 ha2 (fun _ _ => trivial)) (fun b _ => funext fun u => ?_)
    dsimp only [Function.comp_apply]
    by_cases e1 : ∃ i : Fin (q + 1 + d), f1 i = u
    · have ne2 : ¬ ∃ j : Fin q, f2 j = u := by
        rintro ⟨j, hj⟩; exact h12 e1.choose j (e1.choose_spec.trans hj.symm)
      rw [ite_eq_left e1, ite_eq_right ne2]; exact (ite_eq_left e1).symm
    · rw [ite_eq_right e1]; exact (ite_eq_right e1).symm

private def headerBit (q d' : Nat) (k : Fin (frameAddressBits q d')) : Bool :=
  decide (k.val < q + 1 + d' ∨ (q + 2 + d' ≤ k.val ∧ k.val < 2 * q + 2 + d'))

private theorem frameHeader_eq_headerBit (q d' : Nat) {w : Nat}
    (dst : Fin (frameAddressBits q d') → Fin w) (hdst : Function.Injective dst) (b : Bits w) (u : Fin w) :
    (if ∃ i : Fin (q + 1 + d'), dst ⟨i.val, by unfold frameAddressBits; omega⟩ = u then !(b u)
     else if ∃ i : Fin q, dst ⟨q + 2 + d' + i.val, by unfold frameAddressBits; omega⟩ = u then !(b u)
     else b u) =
    if h : ∃ k : Fin (frameAddressBits q d'), dst k = u then Bool.xor (b u) (headerBit q d' h.choose) else b u := by
  by_cases hu : ∃ k : Fin (frameAddressBits q d'), dst k = u
  · rw [dite_eq_left hu]
    set k := hu.choose
    have hku : dst k = u := hu.choose_spec
    by_cases c1 : k.val < q + 1 + d'
    · have e1 : ∃ i : Fin (q + 1 + d'), dst ⟨i.val, by unfold frameAddressBits; omega⟩ = u := ⟨⟨k.val, c1⟩, hku⟩
      simp [e1, headerBit, c1]
    · have ne1 : ¬ ∃ i : Fin (q + 1 + d'), dst ⟨i.val, by unfold frameAddressBits; omega⟩ = u := by
        rintro ⟨i, hi⟩; have := congrArg Fin.val (hdst (hi.trans hku.symm)); dsimp at this; omega
      by_cases c2 : q + 2 + d' ≤ k.val ∧ k.val < 2 * q + 2 + d'
      · have e2 : ∃ i : Fin q, dst ⟨q + 2 + d' + i.val, by unfold frameAddressBits; omega⟩ = u :=
          ⟨⟨k.val - (q + 2 + d'), by omega⟩, by simpa [show q + 2 + d' + (k.val - (q + 2 + d')) = k.val by omega] using hku⟩
        simp [ne1, e2, headerBit, c2]
      · have ne2 : ¬ ∃ i : Fin q, dst ⟨q + 2 + d' + i.val, by unfold frameAddressBits; omega⟩ = u := by
          rintro ⟨i, hi⟩; have := congrArg Fin.val (hdst (hi.trans hku.symm)); dsimp at this; omega
        simp [ne1, ne2, headerBit, c1, c2]
  · rw [dite_eq_right hu]
    have ne1 : ¬ ∃ i : Fin (q + 1 + d'), dst ⟨i.val, by unfold frameAddressBits; omega⟩ = u := by
      rintro ⟨i, hi⟩; exact hu ⟨_, hi⟩
    have ne2 : ¬ ∃ i : Fin q, dst ⟨q + 2 + d' + i.val, by unfold frameAddressBits; omega⟩ = u := by
      rintro ⟨i, hi⟩; exact hu ⟨_, hi⟩
    simp [ne1, ne2]

private def framedBit (q d' : Nat) (payload : Bits d') (k : Fin (frameAddressBits q d')) : Bool :=
  if h : 2 * q + d' + 3 ≤ k.val then payload ⟨k.val - (2 * q + d' + 3), by have := k.isLt; unfold frameAddressBits at this; omega⟩
  else headerBit q d' k

private theorem decodeAddress_framedBit (q d' : Nat) (payload : Bits d') :
    decodeAddress (framedBit q d' payload) = ThresholdEncoding.unary q ++ List.ofFn payload := by
  refine decodeAddress_framed q d' payload _ ?_ ?_ ?_ ?_ ?_
  · intro i; simp [framedBit, headerBit, show ¬ 2 * q + d' + 3 ≤ i.val by omega, i.isLt]
  · simp [framedBit, headerBit, show ¬ 2 * q + d' + 3 ≤ q + 1 + d' by omega]
  · intro i; simp [framedBit, headerBit, show ¬ 2 * q + d' + 3 ≤ q + 2 + d' + i.val by omega,
      show ¬ q + 2 + d' + i.val < q + 1 + d' by omega, show q + 2 + d' + i.val < 2 * q + 2 + d' by omega]
  · simp [framedBit, headerBit, show ¬ 2 * q + d' + 3 ≤ 2 * q + 2 + d' by omega,
      show ¬ 2 * q + 2 + d' < q + 1 + d' by omega]
  · intro j; simp [framedBit]

private noncomputable def batchFrameFn (q d' : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (_hanc : wires + l.width * frameAddressBits q d' ≤ n)
    (encode : Bits l.addressBits → Bits d') (b : Bits n) (u : Fin n) : Bool :=
  if h : ∃ p : Fin l.width × Fin (frameAddressBits q d'),
      wires + (finProdFinEquiv p).val = u.val then
    Bool.xor (b u) (framedBit q d' (encode ((l.basis (restrictBits hw b)).1 h.choose.1)) h.choose.2)
  else b u

private theorem batchFrameFn_actsAs_fold (q d' : Nat) {wires n cut : Nat} (hw : wires ≤ n)
    (l : Layout wires) (hanc : wires + l.width * frameAddressBits q d' ≤ cut) (hcut : cut ≤ n)
    (encode : Bits l.addressBits → Bits d')
    (laneGates : Fin l.width → List (Call elementaryLib n))
    (hlane : ∀ lane : Fin l.width,
      let dst : Fin (frameAddressBits q d') → Fin n := fun k =>
        ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩
      ActsAs (laneGates lane) (fun b => ∀ i : Fin n, cut ≤ i.val → b i = false)
        (fun b u => if h : ∃ k : Fin (frameAddressBits q d'), dst k = u then
          Bool.xor (b u) (framedBit q d' (encode ((l.basis (restrictBits hw b)).1 lane)) h.choose) else b u)) :
    ActsAs ((List.finRange l.width).flatMap laneGates)
      (fun b => ∀ i : Fin n, cut ≤ i.val → b i = false)
      (batchFrameFn q d' hw l (hanc.trans hcut) encode) := by
  let Q (b : Bits n) : Prop := ∀ i : Fin n, cut ≤ i.val → b i = false
  set fa := frameAddressBits q d'
  have hgen : ∀ (js : List (Fin l.width)), js.Nodup →
      ActsAs (js.flatMap laneGates) Q (fun b u =>
        if h : ∃ lane ∈ js, ∃ k : Fin fa, wires + (finProdFinEquiv (lane, k)).val = u.val then
          Bool.xor (b u) (framedBit q d' (encode ((l.basis (restrictBits hw b)).1 h.choose))
            h.choose_spec.2.choose)
        else b u) := by
    intro js hnd; induction js with
    | nil => exact actsAs_congr (actsAs_nil Q) (fun _ _ => funext fun _ => by simp)
    | cons lane rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      have hpres : ∀ b, Q b → Q (fun u =>
          if h : ∃ ln ∈ rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val then
            Bool.xor (b u) (framedBit q d' (encode ((l.basis (restrictBits hw b)).1 h.choose))
              h.choose_spec.2.choose)
          else b u) := by
        intro b hb i hi
        dsimp only
        rw [dite_eq_right (by rintro ⟨ln, _, k, he⟩; have := (finProdFinEquiv (ln, k)).isLt; omega)]
        exact hb i hi
      refine actsAs_congr (actsAs_append (hlane lane) (ih hnd.2) hpres) (fun b _ => funext fun u => ?_)
      dsimp only [Function.comp_apply]
      set b' : Bits n := fun u =>
        if h : ∃ ln ∈ rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val then
          Bool.xor (b u) (framedBit q d' (encode ((l.basis (restrictBits hw b)).1 h.choose))
            h.choose_spec.2.choose)
        else b u
      have hb'_lo : restrictBits hw b' = restrictBits hw b := by
        funext i; dsimp only [restrictBits, b']
        rw [dite_eq_right (by rintro ⟨ln, _, k, he⟩; have := i.isLt; omega)]
      by_cases ek : ∃ k : Fin fa, (⟨wires + (finProdFinEquiv (lane, k)).val, by
          have := (finProdFinEquiv (lane, k)).isLt; omega⟩ : Fin n) = u
      · have hkv : wires + (finProdFinEquiv (lane, ek.choose)).val = u.val := congrArg Fin.val ek.choose_spec
        have hnr : ¬ ∃ ln ∈ rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val := by
          rintro ⟨ln, hln, k, he⟩
          have hp := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show (finProdFinEquiv (ln, k)).val =
            (finProdFinEquiv (lane, ek.choose)).val by omega)))
          exact hnd.1 (hp.1 ▸ hln)
        have hall : ∃ ln ∈ lane :: rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val :=
          ⟨lane, List.mem_cons_self, ek.choose, hkv⟩
        have hp := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show (finProdFinEquiv (hall.choose, hall.choose_spec.2.choose)).val =
          (finProdFinEquiv (lane, ek.choose)).val by have := hall.choose_spec.2.choose_spec; omega)))
        rw [dite_eq_left ek, dite_eq_left hall, dite_eq_right hnr, hb'_lo]
        congr 1
        exact congrArg₂ (fun ln k => framedBit q d' (encode ((l.basis (restrictBits hw b)).1 ln)) k) hp.1.symm hp.2.symm
      · rw [dite_eq_right ek]
        have hne : ¬ ∃ k : Fin fa, wires + (finProdFinEquiv (lane, k)).val = u.val := by
          rintro ⟨k, hk⟩; exact ek ⟨k, Fin.ext hk⟩
        by_cases hr : ∃ ln ∈ rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val
        · have hall : ∃ ln ∈ lane :: rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val :=
            ⟨hr.choose, List.mem_cons_of_mem _ hr.choose_spec.1, hr.choose_spec.2⟩
          rw [dite_eq_left hr, dite_eq_left hall]
          have hp := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show
            (finProdFinEquiv (hr.choose, hr.choose_spec.2.choose)).val =
            (finProdFinEquiv (hall.choose, hall.choose_spec.2.choose)).val by
              have := hr.choose_spec.2.choose_spec; have := hall.choose_spec.2.choose_spec; omega)))
          congr 1
          exact congrArg₂ (fun ln k => framedBit q d' (encode ((l.basis (restrictBits hw b)).1 ln)) k) hp.1 hp.2
        · have hall : ¬ ∃ ln ∈ lane :: rest, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val := by
            rintro ⟨ln, hlm, hk⟩; rcases List.mem_cons.mp hlm with rfl | hr'
            · exact hne hk
            · exact hr ⟨ln, hr', hk⟩
          rw [dite_eq_right hr, dite_eq_right hall]
  refine actsAs_congr (hgen (List.finRange l.width) (List.nodup_finRange _)) (fun b _ => funext fun u => ?_)
  dsimp only [batchFrameFn]
  by_cases h1 : ∃ ln ∈ List.finRange l.width, ∃ k : Fin fa, wires + (finProdFinEquiv (ln, k)).val = u.val
  · have h2 : ∃ p : Fin l.width × Fin fa, wires + (finProdFinEquiv p).val = u.val :=
      ⟨(h1.choose, h1.choose_spec.2.choose), h1.choose_spec.2.choose_spec⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    have hp := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show
      (finProdFinEquiv (h1.choose, h1.choose_spec.2.choose)).val = (finProdFinEquiv h2.choose).val by
        have := h1.choose_spec.2.choose_spec; have := h2.choose_spec; omega)))
    congr 1
    exact congrArg₂ (fun ln k => framedBit q d' (encode ((l.basis (restrictBits hw b)).1 ln)) k) hp.1 hp.2
  · have h2 : ¬ ∃ p : Fin l.width × Fin fa, wires + (finProdFinEquiv p).val = u.val := by
      rintro ⟨⟨ln, k⟩, he⟩; exact h1 ⟨ln, List.mem_finRange ln, k, he⟩
    rw [dite_eq_right h1, dite_eq_right h2]

private theorem framedLayout_slots_inj (fa : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * fa ≤ n) :
    Function.Injective (fun i : Fin (l.width * fa + l.width) =>
      if hi : i.val < l.width * fa then
        (⟨wires + i.val, by omega⟩ : Fin n)
      else
        let lane := i.val - l.width * fa
        let orig := l.order ⟨l.width * l.addressBits + lane, by have := l.fits; omega⟩
        ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩) := by
  intro i j hij
  by_cases hi : i.val < l.width * fa <;> by_cases hj : j.val < l.width * fa
  · simp only [hi, hj, dite_true] at hij
    have hv := congrArg Fin.val hij; dsimp at hv; exact Fin.ext (by omega)
  · simp only [hi, hj, dite_true, dite_false] at hij
    have hv := congrArg Fin.val hij; dsimp at hv
    have hlt := (l.order ⟨l.width * l.addressBits + (j.val - l.width * fa), by have := l.fits; omega⟩).isLt
    omega
  · simp only [hi, hj, dite_true, dite_false] at hij
    have hv := congrArg Fin.val hij; dsimp at hv
    have hlt := (l.order ⟨l.width * l.addressBits + (i.val - l.width * fa), by have := l.fits; omega⟩).isLt
    omega
  · simp only [hi, hj, dite_false] at hij
    have hv := congrArg (Fin.val (n := n)) hij; dsimp at hv
    have ho := congrArg Fin.val (l.order.injective (Fin.ext hv)); dsimp at ho
    exact Fin.ext (by omega)

private theorem framed_stage_conjugate (q d' : Nat) {wires n cut : Nat} (hw : wires ≤ n)
    (l : Layout wires) (hanc : wires + l.width * frameAddressBits q d' ≤ cut) (hcut : cut ≤ n)
    (fg : List (Call elementaryLib n)) (encode : Bits l.addressBits → Bits d')
    (hact : ActsAs fg (fun b => ∀ i : Fin n, cut ≤ i.val → b i = false)
      (batchFrameFn q d' hw l (hanc.trans hcut) encode))
    (O : Oracle) (ψ : State wires) :
    let lay := framedLayout (frameAddressBits q d') hw l (hanc.trans hcut)
    let f : Bits l.addressBits → Bool := fun bits => layerThreshold q (binaryValue (encode bits)) O
    let f' : Bits (frameAddressBits q d') → Bool := fun fb =>
      (ClockedVerifier.query (thresholdVerifierLibrary.step ())
        (thresholdVerifierLibrary.time () (frameAddressBits q d'))
        (thresholdVerifierLibrary.space () (frameAddressBits q d'))
        (thresholdVerifierLibrary.initial () (decodeAddress fb))).answer O
    eval fg.reverse
      (basisRelabel lay.basis.symm
        (basisPermutation (batchPermutation f') (basisRelabel lay.basis (eval fg (padState hw ψ))))) =
    padState hw (basisRelabel l.basis.symm
      (basisPermutation (batchPermutation f) (basisRelabel l.basis ψ))) := by
  intro lay f f'
  let fa := frameAddressBits q d'
  have hanc_fa : wires + l.width * fa ≤ cut := hanc
  let P := batchFrameFn q d' hw l (hanc.trans hcut) encode
  let Q (b : Bits n) : Prop := ∀ i : Fin n, cut ≤ i.val → b i = false
  have hclean_Q : ∀ b, CleanAbove (m := wires) b → Q b := fun b hb i hi => hb i (by omega)
  have hfit : l.width * fa + l.width ≤ n := by have := l.fits; omega
  have hinj := framedLayout_slots_inj fa hw l (hanc.trans hcut)
  have hord_addr (lane : Fin l.width) (k : Fin fa) :
      lay.order ⟨(finProdFinEquiv (lane, k)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.le_trans (Nat.le_add_right _ _) lay.fits)⟩ =
      ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩ := by
    have h := placePerm_apply _ hfit hinj ⟨(finProdFinEquiv (lane, k)).val, by
      have := (finProdFinEquiv (lane, k)).isLt; omega⟩
    have hlt := (finProdFinEquiv (lane, k)).isLt
    exact h.trans (by dsimp only; rw [dite_eq_left hlt])
  have hord_tgt (lane : Fin l.width) :
      lay.order ⟨l.width * fa + lane.val, lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) lay.fits⟩ =
      ⟨(l.order ⟨l.width * l.addressBits + lane.val,
          lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩).val,
        lt_of_lt_of_le (l.order _).isLt hw⟩ := by
    have h := placePerm_apply _ hfit hinj ⟨l.width * fa + lane.val, by omega⟩
    have hnot : ¬ l.width * fa + lane.val < l.width * fa := by omega
    simpa [lay, framedLayout, hnot] using h
  have hP_lo : ∀ b (i : Fin n), i.val < wires → P b i = b i := by
    intro b i hi; dsimp only [P, batchFrameFn]
    rw [dite_eq_right (by rintro ⟨p, hp⟩; omega)]
  have hP_res : ∀ b, restrictBits hw (P b) = restrictBits hw b := fun b =>
    funext fun i => hP_lo b ⟨i.val, lt_of_lt_of_le i.isLt hw⟩ i.isLt
  have hcomm : basisRelabel lay.basis.symm
      (basisPermutation (batchPermutation f') (basisRelabel lay.basis (eval fg (padState hw ψ)))) =
      eval fg (padState hw (basisRelabel l.basis.symm
        (basisPermutation (batchPermutation f) (basisRelabel l.basis ψ)))) := by
    apply PiLp.ext; intro b
    let b' : Bits n := lay.basis.symm (batchFlip f' (lay.basis b))
    have hb'_addr (lane : Fin l.width) (k : Fin fa) :
        b' ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩ =
        b ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩ := by
      have h1 : (lay.basis b').1 lane k = b' (lay.order ⟨(finProdFinEquiv (lane, k)).val,
          lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.le_trans (Nat.le_add_right _ _) lay.fits)⟩) :=
        layout_basis_addr lay b' lane k
      have h2 : (lay.basis b).1 lane k = b (lay.order ⟨(finProdFinEquiv (lane, k)).val,
          lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.le_trans (Nat.le_add_right _ _) lay.fits)⟩) :=
        layout_basis_addr lay b lane k
      rw [hord_addr] at h1 h2
      rw [← h1, Equiv.apply_symm_apply]; exact h2
    have hb'_ge_end (i : Fin n) (hi : wires + l.width * fa ≤ i.val) : b' i = b i := by
      let pre : Fin n := lay.order.symm i
      have hpre : l.width * fa + l.width ≤ pre.val := by
        by_contra! hlt
        by_cases ha : pre.val < l.width * fa
        · let pr := finProdFinEquiv.symm ⟨pre.val, ha⟩
          have h1 := hord_addr pr.1 pr.2
          have hpe : (⟨(finProdFinEquiv (pr.1, pr.2)).val, by
              have := (finProdFinEquiv (pr.1, pr.2)).isLt; omega⟩ : Fin n) = pre :=
            Fin.ext (by have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨pre.val, ha⟩); simpa [pr] using this)
          have h2 : i = lay.order pre := (Equiv.apply_symm_apply lay.order i).symm
          rw [hpe] at h1; rw [h1] at h2; have := congrArg Fin.val h2; dsimp at this
          have := (finProdFinEquiv (pr.1, pr.2)).isLt; omega
        · let ln : Fin l.width := ⟨pre.val - l.width * fa, by omega⟩
          have h1 := hord_tgt ln
          have hpe : (⟨l.width * fa + ln.val, by omega⟩ : Fin n) = pre := Fin.ext (by dsimp [ln]; omega)
          have h2 : i = lay.order pre := (Equiv.apply_symm_apply lay.order i).symm
          rw [hpe] at h1; rw [h1] at h2; have := congrArg Fin.val h2; dsimp at this
          have := (l.order ⟨l.width * l.addressBits + ln.val, by have := l.fits; omega⟩).isLt; omega
      let s : Fin (n - (l.width * fa + l.width)) := ⟨pre.val - (l.width * fa + l.width), by omega⟩
      have h1 : (lay.basis b').2.2 s = b' (lay.order ⟨l.width * fa + l.width + s.val, by omega⟩) :=
        layout_basis_work lay b' s
      have h2 : (lay.basis b).2.2 s = b (lay.order ⟨l.width * fa + l.width + s.val, by omega⟩) :=
        layout_basis_work lay b s
      have hpe : lay.order ⟨l.width * fa + l.width + s.val, by omega⟩ = i := by
        have : (⟨l.width * fa + l.width + s.val, by omega⟩ : Fin n) = pre := Fin.ext (by dsimp [s]; omega)
        rw [this]; exact Equiv.apply_symm_apply lay.order i
      rw [hpe] at h1 h2; rw [← h1, Equiv.apply_symm_apply]; exact h2
    have hb'_ge (i : Fin n) (hi : wires ≤ i.val) : b' i = b i := by
      by_cases h1 : i.val < wires + l.width * fa
      · let pr : Fin l.width × Fin fa := finProdFinEquiv.symm ⟨i.val - wires, by omega⟩
        have hie : i = ⟨wires + (finProdFinEquiv (pr.1, pr.2)).val, by
            have := (finProdFinEquiv (pr.1, pr.2)).isLt; omega⟩ := Fin.ext (by
          have hpr_eq : (finProdFinEquiv (pr.1, pr.2)).val = i.val - wires :=
            congrArg Fin.val ((finProdFinEquiv (m := l.width) (n := fa)).apply_symm_apply ⟨i.val - wires, by omega⟩)
          dsimp only at hpr_eq ⊢; omega)
        rw [hie]; exact hb'_addr pr.1 pr.2
      · exact hb'_ge_end i (by omega)
    have hb'_non_tgt (j : Fin wires)
        (hnt : ∀ lane : Fin l.width, j ≠ l.order ⟨l.width * l.addressBits + lane.val,
          lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩) :
        b' ⟨j.val, lt_of_lt_of_le j.isLt hw⟩ = b ⟨j.val, lt_of_lt_of_le j.isLt hw⟩ := by
      let i : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hw⟩
      let pre : Fin n := lay.order.symm i
      have hpre : l.width * fa + l.width ≤ pre.val := by
        by_contra! hlt
        have h2 : i = lay.order pre := (Equiv.apply_symm_apply lay.order i).symm
        by_cases ha : pre.val < l.width * fa
        · let pr := finProdFinEquiv.symm ⟨pre.val, ha⟩
          have h1 := hord_addr pr.1 pr.2
          have hpe : (⟨(finProdFinEquiv (pr.1, pr.2)).val, by
              have := (finProdFinEquiv (pr.1, pr.2)).isLt; omega⟩ : Fin n) = pre :=
            Fin.ext (by have := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨pre.val, ha⟩); simpa [pr] using this)
          rw [hpe] at h1; rw [h1] at h2; have := congrArg Fin.val h2; dsimp [i] at this; have := j.isLt; omega
        · let ln : Fin l.width := ⟨pre.val - l.width * fa, by omega⟩
          have h1 := hord_tgt ln
          have hpe : (⟨l.width * fa + ln.val, by omega⟩ : Fin n) = pre := Fin.ext (by dsimp [ln]; omega)
          rw [hpe] at h1; rw [h1] at h2
          exact hnt ln (Fin.ext (by have := congrArg Fin.val h2; simpa [i] using this))
      let s : Fin (n - (l.width * fa + l.width)) := ⟨pre.val - (l.width * fa + l.width), by omega⟩
      have h1 : (lay.basis b').2.2 s = b' (lay.order ⟨l.width * fa + l.width + s.val, by omega⟩) :=
        layout_basis_work lay b' s
      have h2 : (lay.basis b).2.2 s = b (lay.order ⟨l.width * fa + l.width + s.val, by omega⟩) :=
        layout_basis_work lay b s
      have hpe : lay.order ⟨l.width * fa + l.width + s.val, by omega⟩ = i := by
        have : (⟨l.width * fa + l.width + s.val, by omega⟩ : Fin n) = pre := Fin.ext (by dsimp [s]; omega)
        rw [this]; exact Equiv.apply_symm_apply lay.order i
      rw [hpe] at h1 h2; rw [← h1, Equiv.apply_symm_apply]; exact h2
    have hb'_orig_addr : (l.basis (restrictBits hw b')).1 = (l.basis (restrictBits hw b)).1 := by
      funext lane k; rw [layout_basis_addr, layout_basis_addr]
      refine hb'_non_tgt _ fun ln he => ?_
      have := congrArg Fin.val (l.order.injective he); dsimp at this; have := (finProdFinEquiv (lane, k)).isLt; omega
    have hP_ge_eq (i : Fin n) (hi : wires ≤ i.val) : P b' i = P b i := by
      dsimp only [P, batchFrameFn]
      by_cases hex : ∃ p : Fin l.width × Fin fa, wires + (finProdFinEquiv p).val = i.val
      · rw [dite_eq_left hex, dite_eq_left hex, hb'_ge i hi, hb'_orig_addr]
      · rw [dite_eq_right hex, dite_eq_right hex, hb'_ge i hi]
    have hQb_iff : Q b' ↔ Q b := forall_congr' fun i => imp_congr_right fun hi => by rw [hb'_ge i (by omega)]
    change eval fg (padState hw ψ) b' = eval fg (padState hw _) b
    rw [hact (padState hw ψ) (fun c hc => padState_clean_vanish hw ψ fun h => hc (hclean_Q c h)) b',
        hact (padState hw _) (fun c hc => padState_clean_vanish hw _ fun h => hc (hclean_Q c h)) b]
    by_cases hqb : Q b
    · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) (hQb_iff.mpr hqb)),
          ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hqb)]
      have hcl_iff : CleanAbove (m := wires) (P b') ↔ CleanAbove (m := wires) (P b) :=
        forall_congr' fun i => imp_congr_right fun hi => by rw [hP_ge_eq i hi]
      by_cases hcl : CleanAbove (m := wires) (P b)
      · rw [padState_of_clean hw ψ (hcl_iff.mpr hcl), padState_of_clean hw _ hcl]
        change ψ (restrictBits hw (P b')) = ψ (l.basis.symm (batchFlip f (l.basis (restrictBits hw (P b)))))
        rw [hP_res b', hP_res b]
        apply congrArg ψ; apply l.basis.injective; rw [Equiv.apply_symm_apply]
        refine Prod.ext hb'_orig_addr (Prod.ext (funext fun lane => ?_) (funext fun s => ?_))
        · rw [layout_basis_tgt]
          change restrictBits hw b' (l.order _) =
            Bool.xor ((l.basis (restrictBits hw b)).2.1 lane) (f ((l.basis (restrictBits hw b)).1 lane))
          rw [layout_basis_tgt]
          let ti : Fin wires := l.order ⟨l.width * l.addressBits + lane.val,
            lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) l.fits⟩
          have h1 : (lay.basis b').2.1 lane = b' (lay.order ⟨l.width * fa + lane.val,
              lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) lay.fits⟩) :=
            layout_basis_tgt lay b' lane
          have h2 : (lay.basis b).2.1 lane = b (lay.order ⟨l.width * fa + lane.val,
              lt_of_lt_of_le (Nat.add_lt_add_left lane.isLt _) lay.fits⟩) :=
            layout_basis_tgt lay b lane
          rw [hord_tgt] at h1 h2
          change b' ⟨ti.val, lt_of_lt_of_le ti.isLt hw⟩ = Bool.xor (b ⟨ti.val, lt_of_lt_of_le ti.isLt hw⟩) _
          rw [← h1, Equiv.apply_symm_apply]
          change Bool.xor ((lay.basis b).2.1 lane) (f' ((lay.basis b).1 lane)) = _
          rw [h2]
          congr 1
          have hfb : (lay.basis b).1 lane = framedBit q d' (encode ((l.basis (restrictBits hw b)).1 lane)) := by
            funext k
            have hba : (lay.basis b).1 lane k = b (lay.order ⟨(finProdFinEquiv (lane, k)).val,
                lt_of_lt_of_le (finProdFinEquiv (lane, k)).isLt (Nat.le_trans (Nat.le_add_right _ _) lay.fits)⟩) :=
              layout_basis_addr lay b lane k
            refine hba.trans ((congrArg b (hord_addr lane k)).trans ?_)
            let idx : Fin n := ⟨wires + (finProdFinEquiv (lane, k)).val,
              (Nat.add_lt_add_left (finProdFinEquiv (lane, (k : Fin fa))).isLt wires).trans_le (hanc.trans hcut)⟩
            have h0 : P b idx = false := hcl idx (by dsimp [idx]; omega)
            have hex : ∃ p : Fin l.width × Fin fa, wires + (finProdFinEquiv p).val = idx.val := ⟨(lane, k), rfl⟩
            dsimp only [P, batchFrameFn] at h0; rw [dite_eq_left hex] at h0
            have hp := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show
              (finProdFinEquiv (hex.choose.1, hex.choose.2)).val = (finProdFinEquiv (lane, (k : Fin fa))).val from
                Nat.add_left_cancel hex.choose_spec)))
            rw [hp.1, hp.2] at h0
            change b idx = _
            cases hb : b idx <;> cases hf : framedBit q d' _ k <;> simp_all
          rw [hfb]
          dsimp only [f']
          rw [decodeAddress_framedBit, thresholdVerifierLibrary_answer q fa (by dsimp [fa, frameAddressBits]; omega),
            ThresholdEncoding.readNat_ofFn]
        · rw [layout_basis_work]
          change restrictBits hw b' _ = (l.basis (restrictBits hw b)).2.2 s
          rw [layout_basis_work]
          refine hb'_non_tgt _ fun ln he => ?_
          have := congrArg Fin.val (l.order.injective he); dsimp at this; have := ln.isLt; omega
      · rw [padState_clean_vanish hw ψ (fun h => hcl (hcl_iff.mp h)), padState_clean_vanish hw _ hcl]
    · have hnb' : ¬ Q b' := fun h => hqb (hQb_iff.mp h)
      have hd1 : @decide (∀ i : Fin n, cut ≤ i.val → b' i = false) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hnb'
      have hd2 : @decide (∀ i : Fin n, cut ≤ i.val → b i = false) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hqb
      dsimp only; rw [hd1, hd2]; simp
  exact (congrArg (eval fg.reverse) hcomm).trans (elementary_eval_reverse fg _)

theorem frameBatchGates_length (q : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * frameAddressBits q l.addressBits ≤ n) :
    (frameBatchGates q hw l hanc).length = l.width * (2 * q + 2 * l.addressBits + 1) := by
  have hfm : ∀ {α β : Type} (xs : List α) (g : α → List β) (c : Nat),
      (∀ x ∈ xs, (g x).length = c) → (xs.flatMap g).length = xs.length * c := by
    intro α β xs g c hg; induction xs with
    | nil => simp
    | cons x rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        hg x List.mem_cons_self, ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)), Nat.add_comm]
  rw [frameBatchGates, hfm _ _ (2 * q + 2 * l.addressBits + 1) (fun _ _ => by
    simp [frameLaneGates, frameHeaderGates, copyRegister_length]; omega), List.length_finRange]

private theorem frameBatchGates_actsAs (q : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * frameAddressBits q l.addressBits ≤ n) :
    ActsAs (frameBatchGates q hw l hanc)
      (fun b => ∀ i : Fin n, wires + l.width * frameAddressBits q l.addressBits ≤ i.val → b i = false)
      (batchFrameFn q l.addressBits hw l hanc id) := by
  set d := l.addressBits
  set fa := frameAddressBits q d
  refine batchFrameFn_actsAs_fold q d hw l le_rfl hanc id _ fun lane => ?_
  let src : Fin d → Fin n := fun j =>
    let flat := finProdFinEquiv (lane, j)
    let orig := l.order ⟨flat.val, lt_of_lt_of_le flat.isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩
    ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩
  let dst : Fin fa → Fin n := fun k =>
    ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩
  have hdst : Function.Injective dst := fun i j h => by
    have hv := congrArg Fin.val h; dsimp [dst] at hv
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show
      (finProdFinEquiv (lane, i)).val = (finProdFinEquiv (lane, j)).val by omega)))).2
  have f3inj : Function.Injective (fun j : Fin d => dst ⟨2 * q + d + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩) :=
    fun i j h => by have := congrArg Fin.val (hdst h); dsimp at this; exact Fin.ext (by omega)
  have hsd : ∀ i k, src i ≠ dst k := fun i k h => by
    have hv := congrArg Fin.val h; dsimp [src, dst] at hv
    have hlt := (l.order ⟨(finProdFinEquiv (lane, i)).val,
      lt_of_lt_of_le (finProdFinEquiv (lane, i)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt
    omega
  have ha1 := (frameHeaderGates_spec q d dst hdst).2.2
  have ha2 := copyRegister_actsAs src (fun j : Fin d => dst ⟨2 * q + d + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩)
    f3inj (fun i j => hsd i _)
  have hcomb := actsAs_append ha1 ha2 (fun _ _ => trivial)
  refine actsAs_weaken (actsAs_congr hcomb (fun b _ => funext fun u => ?_))
    (fun _ _ => trivial) (fun b _ hpf i hi => ?_)
  · dsimp only [Function.comp_apply]
    let b1 : Bits n := fun x =>
      if h : ∃ j : Fin d, dst ⟨2 * q + d + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ = x then
        Bool.xor (b x) (b (src h.choose)) else b x
    change (if ∃ i : Fin (q + 1 + d), dst ⟨i.val, by dsimp [fa, frameAddressBits]; omega⟩ = u then !(b1 u)
      else if ∃ i : Fin q, dst ⟨q + 2 + d + i.val, by dsimp [fa, frameAddressBits]; omega⟩ = u then !(b1 u)
      else b1 u) = _
    rw [frameHeader_eq_headerBit q d dst hdst b1 u]
    change (if h : ∃ k : Fin fa, dst k = u then Bool.xor (b1 u) (headerBit q d h.choose) else b1 u) =
      if h : ∃ k : Fin fa, dst k = u then Bool.xor (b u) (framedBit q d (id ((l.basis (restrictBits hw b)).1 lane)) h.choose) else b u
    dsimp only [b1]
    by_cases hu : ∃ k : Fin fa, dst k = u
    · rw [dite_eq_left hu, dite_eq_left hu]
      set k := hu.choose; have hku := hu.choose_spec
      by_cases hk : 2 * q + d + 3 ≤ k.val
      · have hj : ∃ j : Fin d, dst ⟨2 * q + d + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ = u :=
          ⟨⟨k.val - (2 * q + d + 3), by have := k.isLt; dsimp [fa, frameAddressBits] at this; omega⟩,
           by simpa [show 2 * q + d + 3 + (k.val - (2 * q + d + 3)) = k.val by omega] using hku⟩
        rw [dite_eq_left hj]
        have hje : hj.choose.val = k.val - (2 * q + d + 3) := by
          have := congrArg Fin.val (hdst (hj.choose_spec.trans hku.symm)); dsimp at this; omega
        have hh0 : headerBit q d k = false := by simp [headerBit, show ¬ k.val < q + 1 + d by omega,
          show ¬ k.val < 2 * q + 2 + d by omega]
        simp only [hh0, Bool.xor_false, framedBit, hk, dite_true, id]
        rw [layout_basis_addr]
        exact congrArg (fun j : Fin d => b u ^^ b (src j)) (Fin.ext hje)
      · rw [dite_eq_right (by rintro ⟨j, hj⟩; have := congrArg Fin.val (hdst (hj.trans hku.symm)); dsimp at this; omega)]
        simp [framedBit, hk]
    · rw [dite_eq_right hu, dite_eq_right hu, dite_eq_right (by rintro ⟨j, hj⟩; exact hu ⟨_, hj⟩)]
  · have := hpf i hi
    dsimp only at this
    rwa [dite_eq_right (by
      rintro ⟨k, hk⟩; have := congrArg Fin.val hk; dsimp [dst] at this
      have := (finProdFinEquiv (lane, k)).isLt; omega)] at this

private theorem frameGeneralBatchGates_actsAs (q : Nat) {wires n cut : Nat} (hw : wires ≤ n)
    (l : Layout wires) (dec : Bits l.addressBits → Fin ((2 ^ q - 1) + 2))
    (hanc : wires + l.width * frameAddressBits q (q + 1) ≤ cut) (hcut : cut ≤ n)
    (anc : List (Fin n)) (hand : anc.Nodup) (hanc_ge : ∀ a ∈ anc, cut ≤ a.val)
    (hlen : l.addressBits ≤ anc.length + 2) :
    ActsAs (frameGeneralBatchGates q hw l dec (hanc.trans hcut) anc)
      (fun b => ∀ i : Fin n, cut ≤ i.val → b i = false)
      (batchFrameFn q (q + 1) hw l (hanc.trans hcut) (fun bits => binaryTranscript (q + 1) (dec bits).val)) := by
  let d := l.addressBits
  let fa := frameAddressBits q (q + 1)
  have hanc_fa : wires + l.width * fa ≤ cut := hanc
  have hlen_d : d ≤ anc.length + 2 := hlen
  refine batchFrameFn_actsAs_fold q (q + 1) hw l hanc hcut _ _ fun lane => ?_
  let src : Fin d → Fin n := fun j =>
    let flat := finProdFinEquiv (lane, j)
    let orig := l.order ⟨flat.val, lt_of_lt_of_le flat.isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩
    ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩
  let dst : Fin fa → Fin n := fun k =>
    ⟨wires + (finProdFinEquiv (lane, k)).val, by have := (finProdFinEquiv (lane, k)).isLt; omega⟩
  let payload : Fin (q + 1) → Fin n := fun j =>
    dst ⟨2 * q + (q + 1) + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩
  have hdst : Function.Injective dst := fun i j h => by
    have hv := congrArg Fin.val h; dsimp [dst] at hv
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (show
      (finProdFinEquiv (lane, i)).val = (finProdFinEquiv (lane, j)).val by omega)))).2
  have hsrc_inj : Function.Injective src := fun i j h => by
    have hv := congrArg (Fin.val (n := n)) h; dsimp [src] at hv
    have ho := congrArg Fin.val (l.order.injective (Fin.ext hv))
    exact (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext ho))).2
  have hpay_inj : Function.Injective payload := fun i j h => by
    have := congrArg Fin.val (hdst h); dsimp at this; exact Fin.ext (by omega)
  have hsd : ∀ i k, src i ≠ dst k := fun i k h => by
    have hv := congrArg Fin.val h; dsimp [src, dst] at hv
    have hlt := (l.order ⟨(finProdFinEquiv (lane, i)).val,
      lt_of_lt_of_le (finProdFinEquiv (lane, i)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt
    omega
  have ha1 := (frameHeaderGates_spec q (q + 1) dst hdst).2.2
  have ha2 := (lookupGates_spec src payload anc (fun bits => binaryTranscript (q + 1) (dec bits).val)
    hsrc_inj hpay_inj (fun i j => hsd i _) hand
    (fun j h => by
      have := hanc_ge _ h; dsimp [payload, dst] at this
      have := (finProdFinEquiv (lane, (⟨2 * q + (q + 1) + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).isLt
      omega)
    (fun i h => by
      have h1 := hanc_ge _ h
      have h2 := (l.order ⟨(finProdFinEquiv (lane, i)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, i)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt
      dsimp [src] at h1; omega)
    hlen).1
  have ha1' := actsAs_weaken (P := CleanAnc anc) ha1 (fun _ _ => trivial) (fun b _ hpf a ha => by
    have h := hpf a ha
    dsimp only at h
    have hna : ∀ k, dst k ≠ a := fun k he => by
      have := hanc_ge a ha; rw [← he] at this; dsimp [dst] at this
      have := (finProdFinEquiv (lane, k)).isLt; omega
    rw [ite_eq_right (by rintro ⟨i, hi⟩; exact hna _ hi),
        ite_eq_right (by rintro ⟨i, hi⟩; exact hna _ hi)] at h
    exact h)
  have hpres2 : ∀ b, CleanAnc anc b → CleanAnc anc (fun u =>
      if h : ∃ j : Fin (q + 1), payload j = u then Bool.xor (b u) (binaryTranscript (q + 1) (dec (b ∘ src)).val h.choose)
      else b u) := by
    intro b hb a ha
    dsimp only
    rw [dite_eq_right (by
      rintro ⟨j, hj⟩; have := hanc_ge a ha; rw [← hj] at this
      dsimp [payload, dst] at this
      have := (finProdFinEquiv (lane, (⟨2 * q + (q + 1) + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).isLt
      omega)]
    exact hb a ha
  have hcomb := actsAs_append ha1' ha2 hpres2
  refine actsAs_weaken (actsAs_congr hcomb (fun b _ => funext fun u => ?_))
    (fun b hb a ha => hb a (hanc_ge a ha)) (fun b _ hpf i hi => ?_)
  · dsimp only [Function.comp_apply]
    let b1 : Bits n := fun x =>
      if h : ∃ j : Fin (q + 1), payload j = x then Bool.xor (b x) (binaryTranscript (q + 1) (dec (b ∘ src)).val h.choose)
      else b x
    change (if ∃ i : Fin (q + 1 + (q + 1)), dst ⟨i.val, by dsimp [fa, frameAddressBits]; omega⟩ = u then !(b1 u)
      else if ∃ i : Fin q, dst ⟨q + 2 + (q + 1) + i.val, by dsimp [fa, frameAddressBits]; omega⟩ = u then !(b1 u)
      else b1 u) = _
    rw [frameHeader_eq_headerBit q (q + 1) dst hdst b1 u]
    change (if h : ∃ k : Fin fa, dst k = u then Bool.xor (b1 u) (headerBit q (q + 1) h.choose) else b1 u) =
      if h : ∃ k : Fin fa, dst k = u then Bool.xor (b u) (framedBit q (q + 1) (binaryTranscript (q + 1) (dec ((l.basis (restrictBits hw b)).1 lane)).val) h.choose) else b u
    dsimp only [b1]
    by_cases hu : ∃ k : Fin fa, dst k = u
    · rw [dite_eq_left hu, dite_eq_left hu]
      set k := hu.choose; have hku := hu.choose_spec
      by_cases hk : 2 * q + (q + 1) + 3 ≤ k.val
      · have hj : ∃ j : Fin (q + 1), payload j = u :=
          ⟨⟨k.val - (2 * q + (q + 1) + 3), by have := k.isLt; dsimp [fa, frameAddressBits] at this; omega⟩,
           by simpa [payload, show 2 * q + (q + 1) + 3 + (k.val - (2 * q + (q + 1) + 3)) = k.val by omega] using hku⟩
        rw [dite_eq_left hj]
        have hje : hj.choose.val = k.val - (2 * q + (q + 1) + 3) := by
          have := congrArg Fin.val (hdst (hj.choose_spec.trans hku.symm)); dsimp at this; omega
        have hh0 : headerBit q (q + 1) k = false := by
          simp [headerBit, show ¬ k.val < q + 1 + (q + 1) by omega, show ¬ k.val < 2 * q + 2 + (q + 1) by omega]
        simp only [hh0, Bool.xor_false, framedBit, hk, dite_true]
        have hsrc_eq : b ∘ src = (l.basis (restrictBits hw b)).1 lane :=
          funext fun j => (layout_basis_addr l (restrictBits hw b) lane j).symm
        rw [hsrc_eq]
        exact congrArg (fun j : Fin (q + 1) => b u ^^ binaryTranscript (q + 1) (dec ((l.basis (restrictBits hw b)).1 lane)).val j) (Fin.ext hje)
      · rw [dite_eq_right (by rintro ⟨j, hj⟩; have := congrArg Fin.val (hdst (hj.trans hku.symm)); dsimp at this; omega)]
        simp [framedBit, hk]
    · rw [dite_eq_right hu, dite_eq_right hu, dite_eq_right (by rintro ⟨j, hj⟩; exact hu ⟨_, hj⟩)]
  · have := hpf i hi
    dsimp only at this
    rwa [dite_eq_right (by
      rintro ⟨k, hk⟩; have := congrArg Fin.val hk; dsimp [dst] at this
      have := (finProdFinEquiv (lane, k)).isLt; omega)] at this

end FramingGadgets

section M6LiftTheorems

private theorem zero_direct_paidRounds {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) (h : ∀ s ∈ p.stages, s.direct = false) :
    directStageCount p = 0 ∧
    p.paidRounds = (p.stages.filter fun s => decide (0 < s.layout.width)).length ∧
    p.paidRounds ≤ p.stages.length := by
  have hd : directStageCount p = 0 := by
    unfold directStageCount; rw [List.filter_eq_nil_iff.mpr fun s hs => by simp [h s hs]]; rfl
  have hpr : p.paidRounds = (p.stages.filter fun s => decide (0 < s.layout.width)).length := by
    have hf : p.stages.filter (fun s => !s.direct && decide (0 < s.layout.width)) =
        p.stages.filter (fun s => decide (0 < s.layout.width)) := by
      apply List.filter_congr; intro s hs; simp [h s hs]
    unfold Program.paidRounds Program.stage
    rw [← hf]
    have hgen : ∀ (ss : List (Stage lib V wires)),
        ((Finset.range ss.length).filter fun t =>
          (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width).card =
        (ss.filter fun s => !s.direct && decide (0 < s.layout.width)).length := by
      intro ss; induction ss using List.reverseRecOn with
      | nil => simp
      | append_singleton ss s ih =>
        rw [List.filter_append, List.length_append, List.length_append, List.length_singleton,
          ← ih, Finset.range_add_one, Finset.filter_insert]
        have hc : (Finset.range ss.length).filter (fun t =>
            ((ss ++ [s])[t]?.getD Stage.empty).direct = false ∧ 0 < ((ss ++ [s])[t]?.getD Stage.empty).layout.width) =
            (Finset.range ss.length).filter (fun t =>
              (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width) := by
          apply Finset.filter_congr; intro t ht; rw [List.getElem?_append_left (Finset.mem_range.mp ht)]
        rw [hc, List.getElem?_concat_length, Option.getD_some, List.filter_cons, List.filter_nil]
        have hnm : ss.length ∉ (Finset.range ss.length).filter (fun t =>
            (ss[t]?.getD Stage.empty).direct = false ∧ 0 < (ss[t]?.getD Stage.empty).layout.width) := fun h =>
          Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
        cases hd : s.direct <;> by_cases hw : 0 < s.layout.width <;> simp [hw, Finset.card_insert_of_notMem hnm]
    exact hgen p.stages
  exact ⟨hd, hpr, hpr ▸ List.length_filter_le _ _⟩

/-- M6 (uniform gate-level binary threshold lift): lifts any binary-decoded `OP_{2^q - 1}`
`GateQueryProgram` into a `QuantumOracleCircuit.Program` querying `thresholdVerifierLibrary`
with `0` direct stages, identical widths, exact `O(maxWidth * (q + maxAddr))` ancilla overhead,
exact `2 * ∑ width * (2q + 2d + 1)` extra `{X, CNOT}` gates, `budget = 4 * fa + 1`,
`clock = 6 * fa + 1` (at most `1` base-oracle query per branch), and exact state/score match! -/
theorem liftOrderedBinaryProgram_spec (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires)
    (hdec : ∀ s ∈ p.stages, s.decode = binaryCutDecode (2 ^ q - 1) s.layout.addressBits) :
    let lp := liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits
    lp.stages.length = p.rounds ∧
    directStageCount lp = 0 ∧
    lp.paidRounds ≤ p.rounds ∧
    (∀ t (ht : t < p.stages.length), (lp.stage t).layout.width = (p.stages[t]'ht).layout.width ∧
      (lp.stage t).budget thresholdVerifierLibrary = 4 * frameAddressBits q (p.stages[t]'ht).layout.addressBits + 1 ∧
      (lp.stage t).clock thresholdVerifierLibrary = 6 * frameAddressBits q (p.stages[t]'ht).layout.addressBits + 1) ∧
    lp.gateCount = p.gateCount + 2 * (p.stages.map fun s => s.layout.width * (2 * q + 2 * s.layout.addressBits + 1)).sum ∧
    (∀ O : Oracle,
      lp.state thresholdVerifierLibrary lp.stages.length O =
        padState (Nat.le_add_right wires (p.maxWidth * frameAddressBits q p.maxAddressBits))
          (p.state fun cut => layerThreshold q cut.val O)) ∧
    (∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
      lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        p.successProb (thresholdAnswer i) (parityLabel i)) := by
  let wires' := wires + p.maxWidth * frameAddressBits q p.maxAddressBits
  have hw : wires ≤ wires' := Nat.le_add_right _ _
  let lib' := sumLib lib elementaryLib
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  have hmapG : ∀ (gs : List (Call lib wires)) (x : State wires),
      eval (gs.map liftG) (padState hw x) = padState hw (eval gs x) := by
    intro gs x
    rw [show gs.map liftG = (embedGates hw gs).map liftLeftCall by simp [liftG, embedGates, List.map_map],
      eval_liftLeft, eval_embed_padState]
  have hgo : ∀ (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires))
      (hmem : ∀ s ∈ ss, s ∈ p.stages),
      let res := liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG ss hmem
      res.2.length = ss.length ∧
      (∀ u ∈ res.2, u.direct = false) ∧
      res.1.length + (res.2.map fun u => u.gates.length).sum =
        (ss.map fun s => s.gates.length).sum +
          2 * (ss.map fun s => s.layout.width * (2 * q + 2 * s.layout.addressBits + 1)).sum ∧
      ∀ (O : Oracle) (x : State wires),
        res.2.foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st))
          (eval res.1 (padState hw x)) =
          padState hw (runStages ss (fun cut => layerThreshold q cut.val O) x) := by
    intro ss; induction ss with
    | nil => intro _; simp [liftOrderedBinaryProgram.go, runStages]
    | cons s rest ih =>
      intro hmem
      obtain ⟨hl, hd, hgc, hrun⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      have hs := hmem s List.mem_cons_self
      have hanc : wires + s.layout.width * frameAddressBits q s.layout.addressBits ≤ wires' := by
        have hw1 := p.width_le_maxWidth s hs
        have ha1 := p.addressBits_le_maxAddressBits s hs
        have hfa : frameAddressBits q s.layout.addressBits ≤ frameAddressBits q p.maxAddressBits := by
          unfold frameAddressBits; omega
        have := Nat.mul_le_mul hw1 hfa; dsimp [wires']; omega
      refine ⟨by simp [liftOrderedBinaryProgram.go, hl], ?_, ?_, fun O x => ?_⟩
      · intro u hu; simp only [liftOrderedBinaryProgram.go, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rfl
        · exact hd u hu'
      · simp only [liftOrderedBinaryProgram.go, List.map_cons, List.sum_cons, List.length_append,
          List.length_map, List.length_reverse, frameBatchGates_length q hw s.layout hanc]
        omega
      · simp only [liftOrderedBinaryProgram.go, List.foldl_cons, eval_append, eval_liftRight,
          Stage.applyOracle, Stage.question, runStages]
        have hconj := framed_stage_conjugate q s.layout.addressBits hw s.layout le_rfl hanc
          (frameBatchGates q hw s.layout hanc) id (frameBatchGates_actsAs q hw s.layout hanc) O x
        refine (congrArg (fun z => (liftOrderedBinaryProgram.go q p p.width_le_maxWidth
            p.addressBits_le_maxAddressBits hw liftG rest (fun y hy => hmem y (List.mem_cons_of_mem _ hy))).2.foldl
            (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st))
            (eval (liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits
              hw liftG rest (fun y hy => hmem y (List.mem_cons_of_mem _ hy))).1 (eval (s.gates.map liftG) z)))
          hconj).trans ?_
        rw [hmapG, hrun O _]
        congr 1; congr 1
        simp only [GateStage.applyOracle, hdec s hs]
        congr 3; congr 1; funext bits; simp only [Function.comp_apply, binaryCutDecode, id]
        exact (layerThreshold_min_two_pow q (binaryValue bits) O).symm
  obtain ⟨hl, hd, hgc, hrun⟩ := hgo p.stages (fun _ h => h)
  have hgo_get : ∀ (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires))
      (hmem : ∀ s ∈ ss, s ∈ p.stages) (t : Nat) (ht : t < ss.length),
      let res := liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG ss hmem
      ∃ u, res.2[t]? = some u ∧ u.layout.width = (ss[t]'ht).layout.width ∧
        u.budget thresholdVerifierLibrary = 4 * frameAddressBits q (ss[t]'ht).layout.addressBits + 1 ∧
        u.clock thresholdVerifierLibrary = 6 * frameAddressBits q (ss[t]'ht).layout.addressBits + 1 := by
    intro ss; induction ss with
    | nil => intro _ _ ht; simp at ht
    | cons s rest ih =>
      intro hmem t ht; cases t with
      | zero =>
        exact ⟨⟨framedLayout (frameAddressBits q s.layout.addressBits) hw s.layout _, .verifier (), _⟩,
          rfl, rfl, rfl, rfl⟩
      | succ t =>
        exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) t (by simpa using ht)
  let lp := liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits
  have hzp := zero_direct_paidRounds lp hd
  have hfold_state : ∀ (O : Oracle),
      lp.state thresholdVerifierLibrary lp.stages.length O =
        lp.stages.foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st)) lp.start := by
    intro O
    have hgen : ∀ (k : Nat), k ≤ lp.stages.length →
        lp.state thresholdVerifierLibrary k O =
          (lp.stages.take k).foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st)) lp.start := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Program.state, runPrefix]
        change eval (lp.stage k).gates ((lp.stage k).applyOracle thresholdVerifierLibrary O
          (lp.state thresholdVerifierLibrary k O)) = _
        rw [ih (Nat.le_of_succ_le hk), Program.stage, List.getElem?_eq_getElem hk, Option.getD_some]
    simpa [List.take_of_length_le le_rfl] using hgen lp.stages.length le_rfl
  have hst : ∀ O : Oracle,
      lp.state thresholdVerifierLibrary lp.stages.length O =
        padState hw (p.state fun cut => layerThreshold q cut.val O) := by
    intro O
    rw [hfold_state O]
    change (liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG p.stages _).2.foldl _
      (eval (p.prepare.map liftG ++ (liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG p.stages _).1)
        (EuclideanSpace.single (padBits p.input) 1)) = _
    rw [eval_append, ← padState_single hw p.input, hmapG]
    exact hrun O p.start
  refine ⟨hl, hzp.1, hzp.2.2.trans_eq hl, fun t ht => ?_, ?_, hst, fun bg i z => ?_⟩
  · obtain ⟨u, hu, hw', hb', hc'⟩ := hgo_get p.stages (fun _ h => h) t ht
    rw [Program.stage, show (liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits).stages[t]? = some u from hu, Option.getD_some]
    exact ⟨hw', hb', hc'⟩
  · change (p.prepare.map liftG ++ (liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG p.stages _).1).length +
        ((liftOrderedBinaryProgram.go q p p.width_le_maxWidth p.addressBits_le_maxAddressBits hw liftG p.stages _).2.map fun u => u.gates.length).sum =
      p.prepare.length + (p.stages.map fun s => s.gates.length).sum + _
    rw [List.length_append, List.length_map]; omega
  · unfold Program.score GateQueryProgram.successProb
    rw [hst, orderedLayerLabel_installed]
    have hthr : (fun cut : Fin ((2 ^ q - 1) + 2) =>
        layerThreshold q cut.val (install q bg (witnessPayload q (OrderedWitness.active i) z))) =
        thresholdAnswer i := funext fun cut => layerThreshold_installed q cut.val bg i z
    rw [hthr]
    exact eventProbability_padState_read hw p.output (parityLabel i) (p.state (thresholdAnswer i))

/-- M6 (general gate-level threshold lift for arbitrary decoders `s.decode`): lifts ANY
`GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires` into a `QuantumOracleCircuit.Program`
querying `thresholdVerifierLibrary` with `0` direct stages, identical widths, and exact state/score match. -/
theorem liftOrderedGeneralProgram_spec (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires) :
    let fa := frameAddressBits q (q + 1)
    let lp := liftOrderedGeneralProgram q p p.width_le_maxWidth
    lp.stages.length = p.rounds ∧
    directStageCount lp = 0 ∧
    (∀ t (ht : t < p.stages.length), (lp.stage t).layout.width = (p.stages[t]'ht).layout.width ∧
      (lp.stage t).budget thresholdVerifierLibrary = 4 * fa + 1 ∧
      (lp.stage t).clock thresholdVerifierLibrary = 6 * fa + 1) ∧
    (∀ O : Oracle,
      lp.state thresholdVerifierLibrary lp.stages.length O =
        padState (show wires ≤ wires + p.maxWidth * fa + p.maxAddressBits by omega)
          (p.state fun cut => layerThreshold q cut.val O)) ∧
    (∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
      lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) =
        p.successProb (thresholdAnswer i) (parityLabel i)) := by
  let fa := frameAddressBits q (q + 1)
  let base := wires + p.maxWidth * fa
  let wires' := base + p.maxAddressBits
  have hw : wires ≤ wires' := by omega
  have hcut : base ≤ wires' := by omega
  let lib' := sumLib lib elementaryLib
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  let anc : List (Fin wires') :=
    List.ofFn fun i : Fin p.maxAddressBits => ⟨base + i.val, by have := i.isLt; omega⟩
  have hand : anc.Nodup := by
    simp only [anc, List.nodup_ofFn]; intro i j h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  have hanc_ge : ∀ a ∈ anc, base ≤ a.val := by
    intro a ha; simp only [anc, List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩; dsimp; omega
  have hmapG : ∀ (gs : List (Call lib wires)) (x : State wires),
      eval (gs.map liftG) (padState hw x) = padState hw (eval gs x) := by
    intro gs x
    rw [show gs.map liftG = (embedGates hw gs).map liftLeftCall by simp [liftG, embedGates, List.map_map],
      eval_liftLeft, eval_embed_padState]
  have hgo : ∀ (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires))
      (hmem : ∀ s ∈ ss, s ∈ p.stages),
      let res := liftOrderedGeneralProgram.go q p p.width_le_maxWidth hw liftG anc ss hmem
      res.2.length = ss.length ∧
      (∀ u ∈ res.2, u.direct = false) ∧
      ∀ (O : Oracle) (x : State wires),
        res.2.foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st))
          (eval res.1 (padState hw x)) =
          padState hw (runStages ss (fun cut => layerThreshold q cut.val O) x) := by
    intro ss; induction ss with
    | nil => intro _; simp [liftOrderedGeneralProgram.go, runStages]
    | cons s rest ih =>
      intro hmem
      obtain ⟨hl, hd, hrun⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      have hs := hmem s List.mem_cons_self
      have hanc_b : wires + s.layout.width * fa ≤ base := by
        have := Nat.mul_le_mul_right fa (p.width_le_maxWidth s hs); dsimp [base]; omega
      have hlen : s.layout.addressBits ≤ anc.length + 2 := by
        have := p.addressBits_le_maxAddressBits s hs; simp only [anc, List.length_ofFn]; omega
      refine ⟨by simp [liftOrderedGeneralProgram.go, hl], ?_, fun O x => ?_⟩
      · intro u hu; simp only [liftOrderedGeneralProgram.go, List.mem_cons] at hu
        rcases hu with rfl | hu' <;> [rfl; exact hd u hu']
      · simp only [liftOrderedGeneralProgram.go, List.foldl_cons, eval_append, eval_liftRight,
          Stage.applyOracle, Stage.question, runStages]
        have hconj := framed_stage_conjugate q (q + 1) hw s.layout hanc_b hcut
          (frameGeneralBatchGates q hw s.layout s.decode (hanc_b.trans hcut) anc)
          (fun bits => binaryTranscript (q + 1) (s.decode bits).val)
          (frameGeneralBatchGates_actsAs q hw s.layout s.decode hanc_b hcut anc hand hanc_ge hlen) O x
        refine (congrArg (fun z => (liftOrderedGeneralProgram.go q p p.width_le_maxWidth
            hw liftG anc rest (fun y hy => hmem y (List.mem_cons_of_mem _ hy))).2.foldl
            (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st))
            (eval (liftOrderedGeneralProgram.go q p p.width_le_maxWidth hw liftG anc rest
              (fun y hy => hmem y (List.mem_cons_of_mem _ hy))).1 (eval (s.gates.map liftG) z)))
          hconj).trans ?_
        rw [hmapG, hrun O _]
        congr 1; congr 1
        simp only [GateStage.applyOracle]
        congr 3; congr 1; funext bits
        have hlt : (s.decode bits).val < 2 ^ (q + 1) := by
          have := (s.decode bits).isLt; have := Nat.two_pow_pos q; rw [pow_succ]; omega
        simp only [Function.comp_apply, binaryValue_encode, Nat.mod_eq_of_lt hlt]
  have hgo_get : ∀ (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires))
      (hmem : ∀ s ∈ ss, s ∈ p.stages) (t : Nat) (ht : t < ss.length),
      let res := liftOrderedGeneralProgram.go q p p.width_le_maxWidth hw liftG anc ss hmem
      ∃ u, res.2[t]? = some u ∧ u.layout.width = (ss[t]'ht).layout.width ∧
        u.budget thresholdVerifierLibrary = 4 * fa + 1 ∧
        u.clock thresholdVerifierLibrary = 6 * fa + 1 := by
    intro ss; induction ss with
    | nil => intro _ _ ht; simp at ht
    | cons s rest ih =>
      intro hmem t ht; cases t with
      | zero => exact ⟨⟨framedLayout fa hw s.layout _, .verifier (), _⟩, rfl, rfl, rfl, rfl⟩
      | succ t => exact ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) t (by simpa using ht)
  obtain ⟨hl, hd, hrun⟩ := hgo p.stages (fun _ h => h)
  let lp := liftOrderedGeneralProgram q p p.width_le_maxWidth
  have hfold_state : ∀ (O : Oracle),
      lp.state thresholdVerifierLibrary lp.stages.length O =
        lp.stages.foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st)) lp.start := by
    intro O
    have hgen : ∀ (k : Nat), k ≤ lp.stages.length →
        lp.state thresholdVerifierLibrary k O =
          (lp.stages.take k).foldl (fun st u => eval u.gates (u.applyOracle thresholdVerifierLibrary O st)) lp.start := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Program.state, runPrefix]
        change eval (lp.stage k).gates ((lp.stage k).applyOracle thresholdVerifierLibrary O
          (lp.state thresholdVerifierLibrary k O)) = _
        rw [ih (Nat.le_of_succ_le hk), Program.stage, List.getElem?_eq_getElem hk, Option.getD_some]
    simpa [List.take_of_length_le le_rfl] using hgen lp.stages.length le_rfl
  have hst : ∀ O : Oracle,
      lp.state thresholdVerifierLibrary lp.stages.length O =
        padState hw (p.state fun cut => layerThreshold q cut.val O) := by
    intro O; rw [hfold_state O]
    change (liftOrderedGeneralProgram.go q p p.width_le_maxWidth hw liftG anc p.stages _).2.foldl _
      (eval (p.prepare.map liftG ++ (liftOrderedGeneralProgram.go q p p.width_le_maxWidth hw liftG anc p.stages _).1)
        (EuclideanSpace.single (padBits p.input) 1)) = _
    rw [eval_append, ← padState_single hw p.input, hmapG]
    exact hrun O p.start
  refine ⟨hl, (zero_direct_paidRounds lp hd).1, fun t ht => ?_, hst, fun bg i z => ?_⟩
  · obtain ⟨u, hu, hw', hb', hc'⟩ := hgo_get p.stages (fun _ h => h) t ht
    rw [Program.stage, show (liftOrderedGeneralProgram q p p.width_le_maxWidth).stages[t]? = some u from hu, Option.getD_some]
    exact ⟨hw', hb', hc'⟩
  · unfold Program.score GateQueryProgram.successProb
    rw [hst, orderedLayerLabel_installed]
    have hthr : (fun cut : Fin ((2 ^ q - 1) + 2) =>
        layerThreshold q cut.val (install q bg (witnessPayload q (OrderedWitness.active i) z))) =
        thresholdAnswer i := funext fun cut => layerThreshold_installed q cut.val bg i z
    rw [hthr]
    exact eventProbability_padState_read hw p.output (parityLabel i) (p.state (thresholdAnswer i))

/-- M6 concrete gate-level sandwich (`p_Q^* ≤ p_{HW,gate}^* ≤ min 1 (p_Q^* + η)`):
for every layer `q` and schedule `(width, r)`, let `abstractBest` be the attained `OP_{2^q - 1}`
optimum. Then:
1. (Lower bound) There exists a concrete `QuantumOracleCircuit.Program` over
   `sumLib allUnitaryLib elementaryLib` querying `thresholdVerifierLibrary` (with `0` direct stages,
   single-base-query verifier traces, `clock = 6 * (3q + 5) + 1`, and exact batch widths `width t`)
   achieving score `≥ abstractBest` for EVERY rank `i`, background `bg`, and witness vector `z`.
2. (Upper bound) Every `QuantumOracleCircuit.Program` over ANY gate library `lib` and ANY verifier
   library `ver` with `r` stages and paid widths `≤ width t` achieving witness-averaged score
   `≥ rate` for all `i` satisfies `rate ≤ min 1 (abstractBest + η)`. -/
theorem m6_gate_sandwich (q r : Nat) (width : Nat → Nat) :
    ∃ abstractBest : ℝ,
      (∀ rate, LinearBitAchieves (2 ^ q - 1) width r rate ↔ rate ≤ abstractBest) ∧
      (∃ (wires : Nat) (lp : Program (sumLib allUnitaryLib elementaryLib) Unit wires),
        lp.stages.length = r ∧ directStageCount lp = 0 ∧
        (∀ t < r, (lp.stage t).layout.width = width t ∧
          (lp.stage t).budget thresholdVerifierLibrary = 4 * frameAddressBits q (q + 1) + 1 ∧
          (lp.stage t).clock thresholdVerifierLibrary = 6 * frameAddressBits q (q + 1) + 1) ∧
        ∀ (bg : Oracle) (i : Fin ((2 ^ q - 1) + 1)) (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))),
          abstractBest ≤ lp.score thresholdVerifierLibrary q
            (install q bg (witnessPayload q (OrderedWitness.active i) z))) ∧
      (∀ {G V C : Type} {lib : Library G} {wires : Nat} (ver : VerifierLibrary V C)
          (p : Program lib V wires) (bg : Oracle) (rate : ℝ),
        p.stages.length = r →
        (∀ t < r, (if (p.stage t).direct then 0 else (p.stage t).layout.width) = width t) →
        (∀ i : Fin ((2 ^ q - 1) + 1), rate ≤
          ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
            p.score ver q (install q bg (witnessPayload q (OrderedWitness.active i) z))) →
        rate ≤ min 1 (abstractBest + ∑ t ∈ Finset.range r,
          2 * Real.sqrt ((p.stage t).layout.width * (p.stage t).budget ver / (2 ^ (4 * q) : Nat)))) := by
  obtain ⟨best, hfeas, hopt⟩ := gram_sdp_attains (a := 2 ^ q - 1) (width := width) (r := r)
  have hga := (linearBitAchieves_iff_gateAchieves (2 ^ q - 1) width r best).mp (gram_sdp_iff_linear_bit.mp hfeas)
  obtain ⟨wires, p, hpr, hpw, hps⟩ := hga
  obtain ⟨hl, hd, hst, _, hsc⟩ := liftOrderedGeneralProgram_spec q p
  refine ⟨best, fun rate => gram_sdp_iff_linear_bit.symm.trans (hopt rate),
    ⟨_, liftOrderedGeneralProgram q p p.width_le_maxWidth, hl.trans hpr, hd, fun t ht => ?_,
      fun bg i z => (hps i).trans_eq (hsc bg i z).symm⟩,
    fun ver p' bg rate hpr' hpw' hps' => ?_⟩
  · have ht' : t < p.stages.length := Nat.lt_of_lt_of_eq ht hpr.symm
    obtain ⟨hw', hb', hc'⟩ := hst t ht'
    have hw_eq := hpw t ht
    simp only [GateQueryProgram.widthAt, List.getElem?_eq_getElem ht', Option.map_some, Option.getD_some] at hw_eq
    exact ⟨hw'.trans hw_eq, hb', hc'⟩
  · have hlin := program_m4_minimax_transfer ver p' q bg rate hps'
    rw [hpr'] at hlin
    have hstate_unit : ∀ (k : Nat) (O : Oracle), ‖p'.state ver k O‖ = 1 := by
      intro k O; induction k with
      | zero => exact p'.start_unit
      | succ k ih =>
        rw [Program.state, runPrefix]
        change ‖eval (p'.stage k).gates ((p'.stage k).applyOracle ver O (p'.state ver k O))‖ = 1
        rw [eval_norm, Stage.applyOracle, basisRelabel_norm, basisPermutation, basisRelabel_norm, basisRelabel_norm, ih]
    have hle1 : rate ≤ 1 := by
      let z₀ : Witnesses (2 ^ q - 1) (2 ^ (4 * q)) := fun _ => ⟨0, Nat.two_pow_pos _⟩
      have hne : Nonempty (Witnesses (2 ^ q - 1) (2 ^ (4 * q))) := ⟨z₀⟩
      have h0 := hps' 0
      have hbound : ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z *
          p'.score ver q (install q bg (witnessPayload q (OrderedWitness.active 0) z)) ≤
          ∑ z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)), uniformPrior _ z * 1 := by
        apply Finset.sum_le_sum; intro z _
        apply mul_le_mul_of_nonneg_left _ (uniformPrior_nonneg _)
        exact eventProbability_le_one _ _ (hstate_unit _ _)
      rw [← Finset.sum_mul, uniformPrior_total, one_mul] at hbound
      exact h0.trans hbound
    have hle2 : rate - ∑ t ∈ Finset.range r,
        2 * Real.sqrt ((p'.stage t).layout.width * (p'.stage t).budget ver / (2 ^ (4 * q) : Nat)) ≤ best := by
      apply (hopt _).mp
      exact (gram_sdp_schedule_congr hpw').mp (gram_sdp_iff_linear_bit.mpr hlin)
    exact le_min hle1 (by linarith)

/-- M6 instantiation with UQ4: lifts `deutschProgram (2^q - 1) (q + 1)` into a concrete
`sumLib elementaryLib elementaryLib` circuit deciding layer `q` with probability `1` in
`1` paid batch of width `2^(q - 1)` (for `q ≥ 1`), `0` direct queries, polynomial wires
`2^(q-1) * (5q + 8) + 1`, and explicit elementary gate count! -/
theorem m6_deutsch_circuit_spec (q : Nat) (hq : 1 ≤ q) :
    let a := 2 ^ q - 1
    let p := deutschProgram a (q + 1)
    let lp := liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits
    lp.stages.length = 1 ∧
    directStageCount lp = 0 ∧
    lp.paidRounds = 1 ∧
    (lp.stage 0).layout.width = 2 ^ (q - 1) ∧
    (lp.stage 0).budget thresholdVerifierLibrary = 16 * q + 21 ∧
    (lp.stage 0).clock thresholdVerifierLibrary = 24 * q + 31 ∧
    ∀ (bg : Oracle) (i : Fin (a + 1)) (z : Witnesses a (2 ^ (4 * q))),
      lp.score thresholdVerifierLibrary q (install q bg (witnessPayload q (OrderedWitness.active i) z)) = 1 := by
  let a := 2 ^ q - 1
  let p := deutschProgram a (q + 1)
  have hpow : (a + 1) / 2 = 2 ^ (q - 1) := by
    have h2 : a + 1 = 2 ^ q := Nat.sub_add_cancel (Nat.two_pow_pos q)
    have hq1 : 2 ^ q = 2 ^ (q - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hq]
    omega
  have hd : a + 2 ≤ 2 ^ (q + 1) := by
    have := Nat.two_pow_pos q; rw [pow_succ]; omega
  obtain ⟨hl, hdir, _, hst, _, _, hsc⟩ := liftOrderedBinaryProgram_spec q p (fun s hs => by
    simp only [p, deutschProgram, List.mem_singleton] at hs; subst hs; rfl)
  obtain ⟨hw0, hb0, hc0⟩ := hst 0 (by simp [p, deutschProgram])
  have hw0' : ((liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits).stage 0).layout.width =
      2 ^ (q - 1) := by
    rw [hw0]; simp only [p, deutschProgram, List.getElem_cons_zero, deutschPairs, hpow]
  have hpr : (liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits).paidRounds = 1 := by
    unfold Program.paidRounds; rw [hl]
    have h1 : p.rounds = 1 := rfl
    rw [h1, Finset.range_one]
    have hd0 : ((liftOrderedBinaryProgram q p p.width_le_maxWidth p.addressBits_le_maxAddressBits).stage 0).direct = false := rfl
    rw [Finset.filter_true_of_mem (fun t ht => by
      simp only [Finset.mem_singleton] at ht; subst ht; exact ⟨hd0, hw0' ▸ Nat.two_pow_pos _⟩), Finset.card_singleton]
  refine ⟨hl, hdir, hpr, hw0', ?_, ?_, fun bg i z => ?_⟩
  · rw [hb0]; change 4 * (2 * q + 2 * (q + 1) + 3) + 1 = 16 * q + 21; omega
  · rw [hc0]; change 6 * (2 * q + 2 * (q + 1) + 3) + 1 = 24 * q + 31; omega
  · rw [hsc bg i z, deutschProgram_ordered_exact a (q + 1) hd i]

end M6LiftTheorems

section UniformThresholdLift

/-- Helper: `readOrder` is monotone under increasing the wire count (reusing existing wires). -/
theorem readOrder_embed {m n : Nat} (h : m ≤ n) : ∀ (sw : WireCode) (p : Equiv.Perm (Fin m)),
    readOrder m sw = some p → readOrder n sw = some (embedPerm h p)
  | [], p, hp => by
    simp only [readOrder, Option.some.injEq] at hp; subst hp
    simp only [readOrder, Option.some.injEq]; ext i; by_cases hi : i.val < m <;> simp [embedPerm]
  | (a, b) :: rest, p, hp => by
    simp only [readOrder] at hp
    split at hp
    · rename_i hab
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      rcases hp with ⟨rem, hrem, rfl⟩
      have hab' : a < n ∧ b < n := ⟨lt_of_lt_of_le hab.1 h, lt_of_lt_of_le hab.2 h⟩
      simp only [readOrder, hab', and_self, dite_true, readOrder_embed h rest rem hrem,
        bind, Option.bind_some, pure, Option.some.injEq]
      ext i
      by_cases hi : i.val < m
      · have hsw : ((Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i).val =
            ((Equiv.swap (⟨a, hab.1⟩ : Fin m) ⟨b, hab.2⟩) ⟨i.val, hi⟩).val := by
          by_cases hia : i.val = a
          · simp [Equiv.swap_apply_def, Fin.ext_iff, hia]
          · by_cases hib : i.val = b
            · have hba : b ≠ a := fun h => hia (hib.trans h)
              simp [Equiv.swap_apply_def, Fin.ext_iff, hib, hba]
            · simp [Equiv.swap_apply_def, Fin.ext_iff, hia, hib]
        have hlt : ((Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i).val < m := by
          rw [hsw]; exact ((Equiv.swap (⟨a, hab.1⟩ : Fin m) ⟨b, hab.2⟩) ⟨i.val, hi⟩).isLt
        let i' : Fin m := ⟨((Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i).val, hlt⟩
        have heq1 : (Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i = ⟨i'.val, lt_of_lt_of_le i'.isLt h⟩ := rfl
        have heq2 : i = ⟨(⟨i.val, hi⟩ : Fin m).val, lt_of_lt_of_le hi h⟩ := rfl
        change (embedPerm h rem ((Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i)).val =
          (embedPerm h ((Equiv.swap (⟨a, hab.1⟩ : Fin m) ⟨b, hab.2⟩).trans rem) i).val
        rw [heq1, embedPerm_lt h rem i', heq2, embedPerm_lt h _ ⟨i.val, hi⟩]
        exact congrArg (fun j : Fin m => (rem j).val) (Fin.ext hsw)
      · have hne1 : i ≠ ⟨a, hab'.1⟩ := fun he => hi (he ▸ hab.1)
        have hne2 : i ≠ ⟨b, hab'.2⟩ := fun he => hi (he ▸ hab.2)
        have hge : m ≤ i.val := Nat.le_of_not_lt hi
        change (embedPerm h rem ((Equiv.swap (⟨a, hab'.1⟩ : Fin n) ⟨b, hab'.2⟩) i)).val =
          (embedPerm h _ i).val
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, embedPerm_ge h rem i hge, embedPerm_ge h _ i hge]
    · cases hp

/-- Helper: `evalWireCode sw x` computes `(p ⟨x, hx⟩).val` whenever `readOrder n sw = some p`. -/
theorem evalWireCode_eq {n : Nat} : ∀ (sw : WireCode) (p : Equiv.Perm (Fin n)),
    readOrder n sw = some p → ∀ (x : Nat) (hx : x < n), evalWireCode sw x = (p ⟨x, hx⟩).val
  | [], p, hp, x, hx => by
    simp only [readOrder, Option.some.injEq] at hp; subst hp; rfl
  | (a, b) :: rest, p, hp, x, hx => by
    simp only [readOrder] at hp
    split at hp
    · rename_i hab
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
      rcases hp with ⟨rem, hrem, rfl⟩
      simp only [evalWireCode, List.foldl_cons, Equiv.trans_apply]
      let nxt := (Equiv.swap (⟨a, hab.1⟩ : Fin n) ⟨b, hab.2⟩) ⟨x, hx⟩
      have hnxt : (if x = a then b else if x = b then a else x) = nxt.val := by
        by_cases h1 : x = a
        · simp [nxt, Equiv.swap_apply_def, h1]
        · by_cases h2 : x = b
          · have hba : b ≠ a := fun h => h1 (h2.trans h)
            simp [nxt, Equiv.swap_apply_def, Fin.ext_iff, h2, hba]
          · simp [nxt, Equiv.swap_apply_def, Fin.ext_iff, h1, h2]
      rw [hnxt]; exact evalWireCode_eq rest rem hrem nxt.val nxt.isLt
    · cases hp

theorem decode_sum_two_mul {α β : Type} [Encodable α] [Encodable β] (k : Nat) :
    (Encodable.decode (2 * k) : Option (α ⊕ β)) = (Encodable.decode k : Option α).map Sum.inl := by
  rw [Encodable.decode_sum_val, Encodable.decodeSum]
  have h1 : Nat.bodd (2 * k) = false := by simp
  have h2 : Nat.div2 (2 * k) = k := by rw [Nat.div2_val]; omega
  simp [h1, h2]

theorem decode_sum_two_mul_succ {α β : Type} [Encodable α] [Encodable β] (k : Nat) :
    (Encodable.decode (2 * k + 1) : Option (α ⊕ β)) = (Encodable.decode k : Option β).map Sum.inr := by
  rw [Encodable.decode_sum_val, Encodable.decodeSum]
  have h1 : Nat.bodd (2 * k + 1) = true := by simp
  have h2 : Nat.div2 (2 * k + 1) = k := by rw [Nat.div2_val]; omega
  simp

theorem primrec_evalWireCode : Primrec₂ evalWireCode := by
  have hstep : Primrec (fun p : Nat × (Nat × Nat) =>
      if p.1 = p.2.1 then p.2.2 else if p.1 = p.2.2 then p.2.1 else p.1) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd) Primrec.fst)
  exact Primrec.list_foldl Primrec.fst Primrec.snd (hstep.comp Primrec.snd).to₂

theorem primrec_placeListSwapsAux : Primrec (fun t : Nat × Nat × List Nat => placeListSwapsAux t.1 t.2.1 t.2.2) := by
  let stepFn (n : Nat) (st : Nat × List Nat × WireCode) : Nat × List Nat × WireCode :=
    let (s, cur, acc) := st
    match cur with
    | [] => (s, [], acc)
    | x :: rest =>
      if s < n then
        (s + 1, rest.map (fun y => if y = s then x else if y = x then s else y), (s, x) :: acc)
      else (s, [], acc)
  have hiter : ∀ (k n s : Nat) (cur : List Nat) (acc : WireCode),
      cur.length ≤ k →
        (Nat.iterate (stepFn n) k (s, cur, acc)).2.2 = placeListSwapsAux n s cur ++ acc := by
    intro k; induction k with
    | zero => intro n s cur acc hk; cases cur with | nil => rw [placeListSwapsAux]; rfl | cons _ _ => simp at hk
    | succ k ih =>
      intro n s cur acc hk
      rw [Function.iterate_succ_apply]
      cases cur with
      | nil =>
        rw [placeListSwapsAux, List.nil_append]
        have h := ih n s [] acc (Nat.zero_le _)
        rwa [placeListSwapsAux, List.nil_append] at h
      | cons x rest =>
        by_cases hs : s < n
        · simp only [stepFn, hs, ite_true]
          rw [placeListSwapsAux]; simp only [hs, ite_true, List.append_assoc, List.singleton_append]
          exact ih n (s + 1) _ ((s, x) :: acc) (by simp at hk ⊢; omega)
        · rw [placeListSwapsAux]
          simp only [stepFn, hs, ite_false, List.nil_append]
          have h := ih n s [] acc (Nat.zero_le _)
          rwa [placeListSwapsAux, List.nil_append] at h
  have hremap : Primrec (fun p : (Nat × Nat) × List Nat =>
      p.2.map fun y => if y = p.1.1 then p.1.2 else if y = p.1.2 then p.1.1 else y) :=
    Primrec.list_map Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
  have hstep : Primrec (fun p : Nat × (Nat × List Nat × WireCode) => stepFn p.1 p.2) :=
    (Primrec.option_casesOn (Primrec.list_head?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.const []) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair
            (hremap.comp (Primrec.pair
              (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
              (Primrec.list_tail.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
            (Primrec.list_cons.comp
              (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.pair (Primrec.const []) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).to₂).of_eq
      fun p => by rcases p with ⟨n, s, cur, acc⟩; cases cur <;> rfl
  refine (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.nat_iterate (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
      (hstep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂))).of_eq
    fun t => ?_
  rcases t with ⟨n, s, ts⟩
  simpa using hiter ts.length n s ts [] le_rfl

/-- Parsing soundness of `liftThresholdCircuitCode`: whenever `raw` parses as `⟨wires, p⟩` over
`lib`, `liftThresholdCircuitCode q raw` parses over `sumLib lib elementaryLib` as the exact
lifted program `liftOrderedBinaryProgram q`! -/
theorem readCircuit_liftThresholdCircuitCode {G V : Type} [Encodable G] [Encodable V]
    {lib : Library G} {wires : Nat} (q : Nat) {raw : CircuitCode} {p : Program lib V wires}
    (hp : readCircuit lib raw = some ⟨wires, p⟩) :
    let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires :=
      ⟨p.input, p.prepare, p.stages.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, p.output⟩
    readCircuit (sumLib lib elementaryLib) (liftThresholdCircuitCode q raw) =
      some ⟨wires + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
        liftOrderedBinaryProgram q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits⟩ := by
  rcases raw with ⟨rw', input, prepare, stages, output⟩
  simp only [readCircuit] at hp
  split at hp
  · rename_i hlen_in
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp
    rcases hp with ⟨before, hbef, blocks, hblk, out, hout, hpair⟩
    have hrw : rw' = wires := congrArg Sigma.fst hpair
    subst hrw
    have hp_eq : ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before, blocks, out⟩ = p :=
      eq_of_heq (Sigma.mk.inj hpair).2
    subst hp_eq
    let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) rw' :=
      ⟨fun i => input[i.val]'(by rw [hlen_in]; exact i.isLt), before,
        blocks.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, out⟩
    have hmap_wd_ab : ∀ (bcs : List BatchCode) (sts : List (Stage lib V rw')),
        bcs.mapM (readBatch lib rw') = some sts →
        bcs.map (fun b => b.1) = sts.map (fun s => s.layout.width) ∧
        bcs.map (fun b => b.2.1) = sts.map (fun s => s.layout.addressBits) := by
      intro bcs; induction bcs with
      | nil => intro sts h; simp at h; subst h; simp
      | cons bc rest ih =>
        intro sts h; simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at h
        rcases h with ⟨st, hst, sts', hsts', rfl⟩
        rcases bc with ⟨wd, ab, pl, kind, gs⟩
        simp only [readBatch] at hst; split at hst
        · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
          rcases hst with ⟨ord, _, kd, _, cs, _, rfl⟩
          obtain ⟨h1, h2⟩ := ih sts' hsts'
          exact ⟨by simp [h1], by simp [h2]⟩
        · cases hst
    have hmW : (stages.map fun b => b.1).foldr max 0 = gp.maxWidth := by
      simp [gp, GateQueryProgram.maxWidth, GateQueryProgram.schedule, (hmap_wd_ab stages blocks hblk).1,
        Function.comp_def]
    have hmA : (stages.map fun b => b.2.1).foldr max 0 = gp.maxAddressBits := by
      simp [gp, GateQueryProgram.maxAddressBits, (hmap_wd_ab stages blocks hblk).2, Function.comp_def]
    let wires' := rw' + gp.maxWidth * frameAddressBits q gp.maxAddressBits
    have hw : rw' ≤ wires' := Nat.le_add_right _ _
    let lib' := sumLib lib elementaryLib
    let liftG (c : Call lib rw') : Call lib' wires' := liftLeftCall (embedCall hw c)
    have hreadL : ∀ (gcs : List GateCode) (cs : List (Call lib rw')),
        gcs.mapM (readGate lib rw') = some cs →
        (gcs.map fun gc => (2 * gc.1, gc.2)).mapM (readGate lib' wires') = some (cs.map liftG) := by
      intro gcs; induction gcs with
      | nil => intro cs h; simp at h; subst h; rfl
      | cons gc rest ih =>
        intro cs h; simp only [List.mapM_cons, List.map_cons, bind, Option.bind_eq_some_iff,
          pure, Option.some.injEq] at h ⊢
        rcases h with ⟨c, hc, cs', hcs', rfl⟩
        refine ⟨liftG c, ?_, cs'.map liftG, ih cs' hcs', rfl⟩
        simp only [readGate, bind, Option.bind_eq_some_iff] at hc ⊢
        rcases hc with ⟨g, hg, ord, hord, hfit⟩
        split at hfit
        · rename_i hf; cases hfit
          exact ⟨.inl g, by rw [decode_sum_two_mul, hg]; rfl, embedPerm hw ord,
            readOrder_embed hw gc.2 ord hord, by simp [lib', sumLib, hf.trans hw, liftG, liftLeftCall, embedCall]⟩
        · cases hfit
    have hreadX : ∀ (t : Fin wires'), readGate lib' wires' (1, [(0, t.val)]) = some (liftRightCall (mkX t)) := by
      intro t
      have h0 : 0 < wires' := Nat.zero_lt_of_lt t.isLt
      have hx0 : (Encodable.decode 0 : Option ElementaryGate) = some .x := by
        rw [show (0 : Nat) = Encodable.encode ElementaryGate.x from rfl, Encodable.encodek]
      have hdec : (Encodable.decode 1 : Option (G ⊕ ElementaryGate)) = some (.inr .x) := by
        rw [show (1 : Nat) = 2 * 0 + 1 from rfl, decode_sum_two_mul_succ, hx0]; rfl
      simp [readGate, hdec, readOrder, h0, Nat.succ_le_of_lt h0, t.isLt, lib', sumLib, elementaryLib, liftRightCall, mkX]
    have hreadCNOT : ∀ (c t : Fin wires') (hct : c ≠ t),
        readGate lib' wires' (7, placeListSwapsAux wires' 0 [c.val, t.val]) = some (liftRightCall (mkCNOT c t hct)) := by
      intro c t hct
      have hc3 : (Encodable.decode 3 : Option ElementaryGate) = some .cnot := by
        rw [show (3 : Nat) = Encodable.encode ElementaryGate.cnot from rfl, Encodable.encodek]
      have hdec : (Encodable.decode 7 : Option (G ⊕ ElementaryGate)) = some (.inr .cnot) := by
        rw [show (7 : Nat) = 2 * 3 + 1 from rfl, decode_sum_two_mul_succ, hc3]; rfl
      let f : Fin 2 → Fin wires' := fun i => if i = 0 then c else t
      have hlist : [c.val, t.val] = List.ofFn fun i => (f i).val := by simp [List.ofFn_succ, f]
      have hsw : placeListSwapsAux wires' 0 [c.val, t.val] = placeSwaps f := by
        rw [hlist]; exact placeListSwapsAux_eq 0 f
      have hinj : Function.Injective f := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [f]
      have hfit : 2 ≤ wires' := by
        have := c.isLt; have := t.isLt; have : c.val ≠ t.val := fun h => hct (Fin.ext h); omega
      have hfit' : lib'.arity (.inr .cnot) ≤ wires' := hfit
      have hfeq : f = (fun i : Fin 2 => if i.val = 0 then c else t) := funext fun i => by fin_cases i <;> rfl
      change (Option.bind (Encodable.decode 7 : Option (G ⊕ ElementaryGate)) fun g =>
        Option.bind (readOrder wires' (placeListSwapsAux wires' 0 [c.val, t.val])) fun ord =>
          if h : lib'.arity g ≤ wires' then some (⟨g, ord, h⟩ : Call lib' wires') else none) =
        some (⟨.inr .cnot, placePerm (fun i : Fin 2 => if i.val = 0 then c else t), hfit'⟩ : Call lib' wires')
      rw [hdec, Option.bind_some, hsw, readOrder_placeSwaps f hfit hinj, Option.bind_some, dite_eq_left hfit']
      exact congrArg (fun o => some (⟨.inr .cnot, placePerm o, hfit'⟩ : Call lib' wires')) hfeq
    have hmapM_app : ∀ {α β : Type} (f : α → Option β) (xs ys : List α) (ax ay : List β),
        xs.mapM f = some ax → ys.mapM f = some ay → (xs ++ ys).mapM f = some (ax ++ ay) := by
      intro _ _ f xs ys ax ay hx hy; simp [List.mapM_append, hx, hy]
    have hmapM_rev : ∀ {α β : Type} (f : α → Option β) (xs : List α) (ax : List β),
        xs.mapM f = some ax → xs.reverse.mapM f = some ax.reverse := by
      intro _ _ f xs; induction xs with
      | nil => intro ax h; simp at h; subst h; rfl
      | cons x rest ih =>
        intro ax h; simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at h
        rcases h with ⟨a, ha, ax', hax', rfl⟩
        rw [List.reverse_cons, List.reverse_cons]
        exact hmapM_app f rest.reverse [x] ax'.reverse [a] (ih ax' hax') (by simp [ha])
    have hreadRange : ∀ (k : Nat) (fc : Nat → GateCode) (fg : Fin k → Call lib' wires'),
        (∀ i : Fin k, readGate lib' wires' (fc i.val) = some (fg i)) →
        ((List.range k).map fc).mapM (readGate lib' wires') = some ((List.finRange k).map fg) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro fc fg hfg
        rw [List.range_succ, List.finRange_succ_last, List.map_append, List.map_append, List.map_map]
        refine hmapM_app _ _ _ _ _ (ih fc (fun i => fg i.castSucc) (fun i => hfg i.castSucc)) ?_
        have hlast : readGate lib' wires' (fc k) = some (fg (Fin.last k)) := hfg (Fin.last k)
        simp [hlast]
    have hreadFrame : ∀ (l : Layout rw') (pl : WireCode), readOrder rw' pl = some l.order →
        ∀ (hanc : rw' + l.width * frameAddressBits q l.addressBits ≤ wires'),
        let fa := frameAddressBits q l.addressBits
        (((List.range l.width).flatMap fun lane =>
          let base := rw' + lane * fa
          ((List.range (q + 1 + l.addressBits)).map fun i => (1, [(0, base + i)])) ++
          ((List.range q).map fun i => (1, [(0, base + q + 2 + l.addressBits + i)])) ++
          ((List.range l.addressBits).map fun j =>
            (7, placeListSwapsAux wires' 0 [evalWireCode pl (lane * l.addressBits + j),
              base + 2 * q + l.addressBits + 3 + j])))).mapM (readGate lib' wires') =
          some ((frameBatchGates q hw l hanc).map liftRightCall) := by
      intro l pl hpl hanc fa
      have hanc_fa : rw' + l.width * fa ≤ wires' := hanc
      have hfm : ∀ (k : Nat) (fc : Nat → List GateCode) (fg : Fin k → List (Call lib' wires')),
          (∀ i : Fin k, (fc i.val).mapM (readGate lib' wires') = some (fg i)) →
          ((List.range k).flatMap fc).mapM (readGate lib' wires') = some ((List.finRange k).flatMap fg) := by
        intro k; induction k with
        | zero => intro _ _ _; rfl
        | succ k ih =>
          intro fc fg hfg
          rw [List.range_succ, List.finRange_succ_last, List.flatMap_append, List.flatMap_append,
            List.flatMap_map, List.flatMap_singleton, List.flatMap_singleton]
          exact hmapM_app _ _ _ _ _ (ih fc (fun i => fg i.castSucc) (fun i => hfg i.castSucc)) (hfg (Fin.last k))
      rw [frameBatchGates, List.map_flatMap]
      refine hfm l.width _ _ fun lane => ?_
      simp only [frameLaneGates, frameHeaderGates, copyRegister, List.map_append,
        List.ofFn_eq_map, List.map_map]
      have hfpv : ∀ {m n : Nat} (i : Fin m) (j : Fin n), (finProdFinEquiv (i, j)).val = i.val * n + j.val := by
        intro m n i j; simp [Nat.add_comm, Nat.mul_comm]
      refine hmapM_app _ _ _ _ _ (hmapM_app _ _ _ _ _ ?_ ?_) ?_
      · refine hreadRange (q + 1 + l.addressBits) _ _ fun i => ?_
        have hlt : rw' + lane.val * fa + i.val < wires' := by
          have hfp := (finProdFinEquiv (lane, (⟨i.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).isLt
          rw [hfpv] at hfp; dsimp only [Fin.val_mk] at hfp; omega
        refine (hreadX ⟨rw' + lane.val * fa + i.val, hlt⟩).trans ?_
        congr 2; exact congrArg mkX (Fin.ext (by dsimp only; rw [hfpv]; dsimp only [fa, Fin.val_mk]; omega))
      · refine hreadRange q _ _ fun i => ?_
        have hlt : rw' + lane.val * fa + q + 2 + l.addressBits + i.val < wires' := by
          have hfp := (finProdFinEquiv (lane, (⟨q + 2 + l.addressBits + i.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).isLt
          rw [hfpv] at hfp; dsimp only [Fin.val_mk] at hfp; omega
        refine (hreadX ⟨rw' + lane.val * fa + q + 2 + l.addressBits + i.val, hlt⟩).trans ?_
        congr 2; exact congrArg mkX (Fin.ext (by dsimp only; rw [hfpv]; dsimp only [fa, Fin.val_mk]; omega))
      · refine hreadRange l.addressBits _ _ fun j => ?_
        have hflt := (finProdFinEquiv (lane, j)).isLt
        have hfval : (finProdFinEquiv (lane, j)).val = lane.val * l.addressBits + j.val := hfpv lane j
        have hlo : lane.val * l.addressBits + j.val < rw' := by
          have := l.fits; omega
        let c : Fin wires' := ⟨(l.order ⟨(finProdFinEquiv (lane, j)).val,
            lt_of_lt_of_le hflt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).val,
          lt_of_lt_of_le (l.order _).isLt hw⟩
        have ht_lt : rw' + (finProdFinEquiv (lane,
            (⟨2 * q + l.addressBits + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).val < wires' := by
          have := (finProdFinEquiv (lane, (⟨2 * q + l.addressBits + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).isLt
          dsimp only [fa] at this; omega
        let t : Fin wires' := ⟨rw' + (finProdFinEquiv (lane,
            (⟨2 * q + l.addressBits + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩ : Fin fa))).val, ht_lt⟩
        have hct : c ≠ t := fun h => by
          have hv := congrArg Fin.val h; dsimp [c, t] at hv
          have := (l.order ⟨(finProdFinEquiv (lane, j)).val,
            lt_of_lt_of_le hflt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt; omega
        have hev : evalWireCode pl (lane.val * l.addressBits + j.val) = c.val := by
          rw [evalWireCode_eq pl l.order hpl _ hlo]; dsimp [c]; congr 2; exact Fin.ext hfval.symm
        have htv : rw' + lane.val * fa + 2 * q + l.addressBits + 3 + j.val = t.val := by
          dsimp only [t]; rw [hfpv]; dsimp only; omega
        rw [hev, htv]; exact hreadCNOT c t hct
    let liftLCode (gc : GateCode) : GateCode := (2 * gc.1, gc.2)
    let frameCodes (wd ab : Nat) (pl : WireCode) : List GateCode :=
      let fa := frameAddressBits q ab
      (List.range wd).flatMap fun lane =>
        let base := rw' + lane * fa
        ((List.range (q + 1 + ab)).map fun i => (2 * 0 + 1, [(0, base + i)])) ++
        ((List.range q).map fun i => (2 * 0 + 1, [(0, base + q + 2 + ab + i)])) ++
        ((List.range ab).map fun j =>
          (2 * 3 + 1, placeListSwapsAux wires' 0 [evalWireCode pl (lane * ab + j), base + 2 * q + ab + 3 + j]))
    have hgo_read : ∀ (bcs : List BatchCode) (sts : List (Stage lib V rw'))
        (hsub : ∀ s ∈ sts, s ∈ blocks),
        bcs.mapM (readBatch lib rw') = some sts →
        let resC := liftThresholdCircuitCode.go q rw' wires' liftLCode frameCodes bcs
        let resG := liftOrderedBinaryProgram.go q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits hw liftG
          (sts.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩)
          (fun x hx => by
            rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
            exact List.mem_map.mpr ⟨s, hsub s hs, rfl⟩)
        resC.1.mapM (readGate lib' wires') = some resG.1 ∧
        resC.2.mapM (readBatch lib' wires') = some resG.2 := by
      intro bcs; induction bcs with
      | nil => intro sts _ h; simp at h; subst h; exact ⟨rfl, rfl⟩
      | cons bc rest ih =>
        intro sts hsub h
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at h
        rcases h with ⟨st, hst, sts', hsts', rfl⟩
        rcases bc with ⟨wd, ab, pl, kind, gs⟩
        simp only [readBatch] at hst; split at hst
        · rename_i hfit
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hst
          rcases hst with ⟨ord, hord, kd, _, cs, hcs, rfl⟩
          obtain ⟨ih1, ih2⟩ := ih sts' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hsts'
          let l : Layout rw' := ⟨wd, ab, hfit, ord⟩
          have hmem_g : GateStage.mk l (binaryCutDecode (2 ^ q - 1) ab) cs ∈ gp.stages :=
            List.mem_map.mpr ⟨_, hsub _ List.mem_cons_self, rfl⟩
          have hanc : rw' + wd * frameAddressBits q ab ≤ wires' := by
            have hw1 : wd ≤ gp.maxWidth := gp.width_le_maxWidth _ hmem_g
            have ha1 : ab ≤ gp.maxAddressBits := gp.addressBits_le_maxAddressBits _ hmem_g
            have hmul := Nat.mul_le_mul hw1
              (show frameAddressBits q ab ≤ frameAddressBits q gp.maxAddressBits by unfold frameAddressBits; omega)
            dsimp only [wires']; omega
          have hfr := hreadFrame l pl hord hanc
          let fa := frameAddressBits q ab
          have hanc_fa : rw' + wd * fa ≤ wires' := hanc
          let slotsFn : Fin (wd * fa + wd) → Fin wires' := fun i =>
            if hi : i.val < wd * fa then ⟨rw' + i.val, by omega⟩
            else ⟨(ord ⟨wd * ab + (i.val - wd * fa), by omega⟩).val, lt_of_lt_of_le (ord _).isLt hw⟩
          have hslots_eq : (List.range (wd * fa)).map (rw' + ·) ++
              (List.range wd).map (fun lane => evalWireCode pl (wd * ab + lane)) =
              List.ofFn fun i => (slotsFn i).val := by
            apply List.ext_getElem
            · simp
            · intro i hi1 _
              simp only [List.getElem_ofFn, slotsFn]
              by_cases hi : i < wd * fa
              · rw [List.getElem_append_left (by simp [hi])]; simp [hi]
              · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_map, List.length_range,
                  List.getElem_map, List.getElem_range, hi, dite_false]
                exact evalWireCode_eq pl ord hord (wd * ab + (i - wd * fa)) (by simp at hi1; omega)
          have hord' : readOrder wires' (placeListSwapsAux wires' 0
              ((List.range (wd * fa)).map (rw' + ·) ++
                (List.range wd).map (fun lane => evalWireCode pl (wd * ab + lane)))) =
              some (placePerm slotsFn) := by
            rw [hslots_eq, placeListSwapsAux_eq 0 slotsFn]
            exact readOrder_placeSwaps slotsFn (by omega) (framedLayout_slots_inj fa hw l hanc)
          have hgates' : ((frameCodes wd ab pl).reverse ++ gs.map liftLCode ++
              (liftThresholdCircuitCode.go q rw' wires' liftLCode frameCodes rest).1).mapM (readGate lib' wires') =
              some ((frameBatchGates q hw l hanc).reverse.map liftRightCall ++ cs.map liftG ++
                (liftOrderedBinaryProgram.go q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits hw liftG
                  (sts'.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩)
                  (fun x hx => by rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩; exact List.mem_map.mpr ⟨s, hsub s (List.mem_cons_of_mem _ hs), rfl⟩)).1) := by
            have h := hmapM_app _ _ _ _ _ (hmapM_app _ _ _ _ _ (hmapM_rev _ _ _ hfr) (hreadL gs cs hcs)) ih1
            rw [← List.map_reverse] at h
            exact h
          have hfit' : wd * fa + wd ≤ wires' := by omega
          have hdec0 : (readKind (some 0) : Option (QueryKind Unit)) = some (.verifier ()) := rfl
          refine ⟨hfr, ?_⟩
          dsimp only [liftThresholdCircuitCode.go, liftOrderedBinaryProgram.go, List.map_cons]
          simp only [List.mapM_cons, readBatch, hfit', dite_true, hord', hdec0, hgates', ih2,
            bind, Option.bind_some, pure, l, fa, slotsFn]
          rfl
        · cases hst
    obtain ⟨h1, h2⟩ := hgo_read stages blocks (fun _ h => h) hblk
    have hlen_in' : (input ++ List.replicate (wires' - rw') false).length = wires' := by simp [hlen_in]; omega
    have hout_eq : readOutput wires' output = some (out.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩) := by
      cases output with
      | none => simp [readOutput] at hout ⊢; exact hout.symm
      | some idx =>
        simp only [readOutput] at hout ⊢; split at hout
        · rename_i hi; cases hout; simp [lt_of_lt_of_le hi hw]
        · cases hout
    have hprep' : (prepare.map liftLCode ++ (liftThresholdCircuitCode.go q rw' wires' liftLCode frameCodes stages).1).mapM (readGate lib' wires') =
        some (before.map liftG ++ (liftOrderedBinaryProgram.go q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits hw liftG
          (blocks.map fun s => ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩)
          (fun x hx => hx)).1) := hmapM_app _ _ _ _ _ (hreadL prepare before hbef) h1
    have hinit_eq : (fun i : Fin wires' => (input ++ List.replicate (wires' - rw') false)[i.val]'(by rw [hlen_in']; exact i.isLt)) =
        padBits gp.input := by
      funext i; dsimp only [padBits, gp]
      by_cases hi : i.val < rw'
      · rw [dite_eq_left hi, List.getElem_append_left (by omega)]
      · rw [dite_eq_right hi, List.getElem_append_right (by omega), List.getElem_replicate]
    dsimp only [liftThresholdCircuitCode]
    rw [hmW, hmA]
    change readCircuit lib' (wires', input ++ List.replicate (wires' - rw') false,
      prepare.map liftLCode ++ (liftThresholdCircuitCode.go q rw' wires' liftLCode frameCodes stages).1,
      (liftThresholdCircuitCode.go q rw' wires' liftLCode frameCodes stages).2, output) = _
    simp only [readCircuit, hlen_in', dite_true, hprep', h2, hout_eq,
      bind, Option.bind_some, pure, hinit_eq, liftOrderedBinaryProgram]
    rfl
  · cases hp

/-- `liftThresholdCircuitCode` is primitive recursive in `(q, raw)`. -/
theorem primrec_liftThresholdCircuitCode : Primrec₂ liftThresholdCircuitCode := by
  have hlist_range : Primrec List.range := Primrec.list_range
  have hrep_false : Primrec (fun n : Nat => List.replicate n false) :=
    (Primrec.nat_iterate Primrec.id (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂).of_eq
      fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          dsimp only [id]
          rw [Function.iterate_succ_apply', List.replicate_succ]
          exact congrArg (false :: ·) ih
  have hflat : ∀ {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
      {f : α → List β} {g : α × β → List γ}, Primrec f → Primrec g →
      Primrec (fun a => (f a).flatMap fun b => g (a, b)) := by
    intro α β γ _ _ _ f g hf hg
    have heq : ∀ (a : α) (xs : List β), xs.flatMap (fun b => g (a, b)) =
        xs.foldl (fun acc b => acc ++ g (a, b)) [] := by
      intro a xs
      have h : ∀ (ys : List β) (acc : List γ), ys.foldl (fun acc b => acc ++ g (a, b)) acc = acc ++ ys.flatMap (fun b => g (a, b)) := by
        intro ys; induction ys with | nil => simp | cons y rs ih => intro acc; simp [ih, List.append_assoc]
      simpa using (h xs []).symm
    exact (Primrec.list_foldl hf (Primrec.const [])
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (hg.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun a => (heq a (f a)).symm
  have hmax : Primrec (fun xs : List Nat => xs.foldr max 0) := by
    have heq : ∀ xs : List Nat, xs.foldr max 0 = xs.reverse.foldl (fun acc x => max x acc) 0 := by
      intro xs; induction xs with | nil => rfl | cons x rs ih => simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    exact (Primrec.list_foldl Primrec.list_reverse (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂).of_eq
      fun xs => (heq xs).symm
  have hfa : Primrec (fun p : Nat × Nat => frameAddressBits p.1 p.2) := by
    unfold frameAddressBits
    exact Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 3)
  have hliftL : Primrec (fun gs : List GateCode => gs.map fun gc => (2 * gc.1, gc.2)) :=
    Primrec.list_map Primrec.id
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  -- Parameter bundle `cfg = (q, (wires, wires')) : Nat × Nat × Nat`.
  let mkX (t : Nat) : GateCode := (1, [(0, t)])
  have hmkX : Primrec mkX :=
    Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id) (Primrec.const []))
  have hframe : Primrec (fun p : (Nat × Nat × Nat) × (Nat × Nat × WireCode) =>
      let (q, wires, wires') := p.1
      let (wd, ab, pl) := p.2
      let fa := frameAddressBits q ab
      (List.range wd).flatMap fun lane =>
        let base := wires + lane * fa
        ((List.range (q + 1 + ab)).map fun i => mkX (base + i)) ++
        ((List.range q).map fun i => mkX (base + q + 2 + ab + i)) ++
        ((List.range ab).map fun j =>
          (7, placeListSwapsAux wires' 0 [evalWireCode pl (lane * ab + j), base + 2 * q + ab + 3 + j]))) := by
    let body (x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat) : List GateCode :=
      let base := x.1.1.2.1 + x.2 * frameAddressBits x.1.1.1 x.1.2.2.1
      ((List.range (x.1.1.1 + 1 + x.1.2.2.1)).map fun i => mkX (base + i)) ++
      ((List.range x.1.1.1).map fun i => mkX (base + x.1.1.1 + 2 + x.1.2.2.1 + i)) ++
      ((List.range x.1.2.2.1).map fun j =>
        (7, placeListSwapsAux x.1.1.2.2 0 [evalWireCode x.1.2.2.2 (x.2 * x.1.2.2.1 + j), base + 2 * x.1.1.1 + x.1.2.2.1 + 3 + j]))
    refine (hflat (g := body) (hlist_range.comp (Primrec.fst.comp Primrec.snd)) ?_).of_eq fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
    let gq : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let gw : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    let gw' : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    let gab : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    let gpl : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    let gln : Primrec (fun x : ((Nat × Nat × Nat) × (Nat × Nat × WireCode)) × Nat => x.2) := Primrec.snd
    let gfa := hfa.comp (Primrec.pair gq gab)
    let gbase := Primrec.nat_add.comp gw (Primrec.nat_mul.comp gln gfa)
    have hp1 := Primrec.list_map
      (hlist_range.comp (Primrec.nat_add.comp (Primrec.nat_add.comp gq (Primrec.const 1)) gab))
      (hmkX.comp (Primrec.nat_add.comp (gbase.comp Primrec.fst) Primrec.snd)).to₂
    have hp2 := Primrec.list_map (hlist_range.comp gq)
      (hmkX.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (gbase.comp Primrec.fst) (gq.comp Primrec.fst))
          (Primrec.const 2)) (gab.comp Primrec.fst)) Primrec.snd)).to₂
    have hp3 := Primrec.list_map (hlist_range.comp gab)
      (Primrec.pair (Primrec.const 7)
        (primrec_placeListSwapsAux.comp (Primrec.pair (gw'.comp Primrec.fst)
          (Primrec.pair (Primrec.const 0)
            (Primrec.list_cons.comp
              (primrec_evalWireCode.comp (gpl.comp Primrec.fst)
                (Primrec.nat_add.comp (Primrec.nat_mul.comp (gln.comp Primrec.fst) (gab.comp Primrec.fst)) Primrec.snd))
              (Primrec.list_cons.comp
                (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
                  (Primrec.nat_add.comp (gbase.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) (gq.comp Primrec.fst)))
                  (gab.comp Primrec.fst)) (Primrec.const 3)) Primrec.snd)
                (Primrec.const []))))))).to₂
    exact Primrec.list_append.comp (Primrec.list_append.comp hp1 hp2) hp3
  let goStep (cfg : Nat × Nat × Nat) (acc : List GateCode × List BatchCode) (bc : BatchCode) :
      List GateCode × List BatchCode :=
    let (q, wires, wires') := cfg
    let (wd, ab, pl, _, gs) := bc
    let fa := frameAddressBits q ab
    let fg := (List.range wd).flatMap fun lane =>
      let base := wires + lane * fa
      ((List.range (q + 1 + ab)).map fun i => mkX (base + i)) ++
      ((List.range q).map fun i => mkX (base + q + 2 + ab + i)) ++
      ((List.range ab).map fun j =>
        (7, placeListSwapsAux wires' 0 [evalWireCode pl (lane * ab + j), base + 2 * q + ab + 3 + j]))
    (fg, (wd, fa, placeListSwapsAux wires' 0
      ((List.range (wd * fa)).map (wires + ·) ++
        (List.range wd).map fun lane => evalWireCode pl (wd * ab + lane)),
      some 0, fg.reverse ++ gs.map (fun gc => (2 * gc.1, gc.2)) ++ acc.1) :: acc.2)
  have hgo_eq : ∀ (q wires wires' : Nat) (bcs : List BatchCode),
      liftThresholdCircuitCode.go q wires wires' (fun gc => (2 * gc.1, gc.2))
        (fun wd ab pl =>
          let fa := frameAddressBits q ab
          (List.range wd).flatMap fun lane =>
            let base := wires + lane * fa
            ((List.range (q + 1 + ab)).map fun i => (2 * 0 + 1, [(0, base + i)])) ++
            ((List.range q).map fun i => (2 * 0 + 1, [(0, base + q + 2 + ab + i)])) ++
            ((List.range ab).map fun j =>
              (2 * 3 + 1, placeListSwapsAux wires' 0 [evalWireCode pl (lane * ab + j), base + 2 * q + ab + 3 + j])))
        bcs = bcs.reverse.foldl (goStep (q, wires, wires')) ([], []) := by
    intro q wires wires' bcs; induction bcs with
    | nil => rfl
    | cons bc rest ih =>
      rcases bc with ⟨wd, ab, pl, k, gs⟩
      simp only [liftThresholdCircuitCode.go, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih]; rfl
  have hgoStep : Primrec (fun p : (Nat × Nat × Nat) × ((List GateCode × List BatchCode) × BatchCode) =>
      goStep p.1 p.2.1 p.2.2) := by
    let gcfg : Primrec (fun p : (Nat × Nat × Nat) × ((List GateCode × List BatchCode) × BatchCode) => p.1) := Primrec.fst
    let gq := Primrec.fst.comp gcfg
    let gw := Primrec.fst.comp (Primrec.snd.comp gcfg)
    let gw' := Primrec.snd.comp (Primrec.snd.comp gcfg)
    let gacc : Primrec (fun p : (Nat × Nat × Nat) × ((List GateCode × List BatchCode) × BatchCode) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    let gbc : Primrec (fun p : (Nat × Nat × Nat) × ((List GateCode × List BatchCode) × BatchCode) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    let gwd := Primrec.fst.comp gbc
    let gab := Primrec.fst.comp (Primrec.snd.comp gbc)
    let gpl := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp gbc))
    let ggs := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp gbc)))
    let gfa := hfa.comp (Primrec.pair gq gab)
    let gfg := hframe.comp (Primrec.pair gcfg (Primrec.pair gwd (Primrec.pair gab gpl)))
    let gsl1 := Primrec.list_map (hlist_range.comp (Primrec.nat_mul.comp gwd gfa))
      (Primrec.nat_add.comp (gw.comp Primrec.fst) Primrec.snd).to₂
    let gsl2 := Primrec.list_map (hlist_range.comp gwd)
      (primrec_evalWireCode.comp (gpl.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (gwd.comp Primrec.fst) (gab.comp Primrec.fst)) Primrec.snd)).to₂
    let gpl' := primrec_placeListSwapsAux.comp (Primrec.pair gw' (Primrec.pair (Primrec.const 0)
      (Primrec.list_append.comp gsl1 gsl2)))
    exact Primrec.pair gfg (Primrec.list_cons.comp
      (Primrec.pair gwd (Primrec.pair gfa (Primrec.pair gpl' (Primrec.pair (Primrec.const (some 0))
        (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_reverse.comp gfg) (hliftL.comp ggs))
          (Primrec.fst.comp gacc))))))
      (Primrec.snd.comp gacc))
  have hgo : Primrec (fun p : (Nat × Nat × Nat) × List BatchCode =>
      p.2.reverse.foldl (goStep p.1) ([], [])) :=
    Primrec.list_foldl (Primrec.list_reverse.comp Primrec.snd) (Primrec.const ([], []))
      (hgoStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  let gq : Primrec (fun p : Nat × CircuitCode => p.1) := Primrec.fst
  let gw : Primrec (fun p : Nat × CircuitCode => p.2.1) := Primrec.fst.comp Primrec.snd
  let gin : Primrec (fun p : Nat × CircuitCode => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let gpr : Primrec (fun p : Nat × CircuitCode => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let gst : Primrec (fun p : Nat × CircuitCode => p.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let gout : Primrec (fun p : Nat × CircuitCode => p.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  let gmW := hmax.comp (Primrec.list_map gst (Primrec.fst.comp Primrec.snd).to₂)
  let gmA := hmax.comp (Primrec.list_map gst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).to₂)
  let gw' := Primrec.nat_add.comp gw (Primrec.nat_mul.comp gmW (hfa.comp (Primrec.pair gq gmA)))
  let gres := hgo.comp (Primrec.pair (Primrec.pair gq (Primrec.pair gw gw')) gst)
  refine (Primrec.of_eq (g := fun p : Nat × CircuitCode => liftThresholdCircuitCode p.1 p.2)
    (Primrec.pair gw' (Primrec.pair
      (Primrec.list_append.comp gin (hrep_false.comp (Primrec.nat_sub.comp gw' gw)))
      (Primrec.pair (Primrec.list_append.comp (hliftL.comp gpr) (Primrec.fst.comp gres))
        (Primrec.pair (Primrec.snd.comp gres) gout)))) fun p => ?_).to₂
  rcases p with ⟨q, w, inp, pr, st, out⟩
  dsimp only [liftThresholdCircuitCode]
  rw [hgo_eq]

/-- M6 uniform `Nat.Partrec.Code` lift: given ANY `code : Nat.Partrec.Code` generating binary-decoded
`OP_{2^q - 1}` circuits over `lib`, returns a single `code' : Nat.Partrec.Code` over
`sumLib lib elementaryLib` with `TotalCircuitCode`, exact lifted semantics on
`thresholdVerifierLibrary`, `PolynomialResources` (whenever `code` has polynomial resources),
and `SublogRounds` (whenever `code` has sublogarithmic `stages.length`)! -/
theorem uniform_liftThreshold_code {G V C : Type} [Encodable G] [Encodable V]
    (lib : Library G) (ver : VerifierLibrary V C) (code : Nat.Partrec.Code)
    (htot : TotalCircuitCode (V := V) lib code) :
    ∃ code' : Nat.Partrec.Code,
      TotalCircuitCode (V := Unit) (sumLib lib elementaryLib) code' ∧
      (∀ q,
        let c := circuitAt (V := V) lib code q
        let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
          ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
            ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
        circuitAt (V := Unit) (sumLib lib elementaryLib) code' q =
          ⟨c.1 + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
            liftOrderedBinaryProgram q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits⟩) ∧
      (PolynomialResources lib ver code →
        (∀ q, ∀ s ∈ (circuitAt (V := V) lib code q).2.stages, s.layout.addressBits ≤ (circuitAt (V := V) lib code q).1) →
        PolynomialResources (sumLib lib elementaryLib) thresholdVerifierLibrary code') ∧
      ((∀ δ : ℝ, 0 < δ → ∃ cutoff : Nat, ∀ q ≥ cutoff,
          ((circuitAt (V := V) lib code q).2.stages.length : ℝ) * Real.log ((q : ℝ) + 1) ≤ δ * (q : ℝ)) →
        SublogRounds (V := Unit) (sumLib lib elementaryLib) code') := by
  have hcomp_tr : Computable (fun p : Nat × Nat =>
      Option.casesOn (motive := fun _ => Nat) (Encodable.decode p.2 : Option CircuitCode) 0
        (fun raw => Encodable.encode (liftThresholdCircuitCode p.1 raw))) :=
    (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const 0)
      (Primrec.encode.comp (primrec_liftThresholdCircuitCode.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to_comp
  obtain ⟨cTr, hcTr⟩ := Nat.Partrec.Code.exists_code.mp hcomp_tr.partrec
  let code' := cTr.comp (Nat.Partrec.Code.pair Nat.Partrec.Code.id code)
  have hmem' (q : Nat) :
      let c := circuitAt (V := V) lib code q
      let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
        ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
          ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
      ∃ (num' : Nat) (raw : CircuitCode),
        num' ∈ code'.eval q ∧
        Encodable.decode num' = some (liftThresholdCircuitCode q raw) ∧
        readCircuit (V := Unit) (sumLib lib elementaryLib) (liftThresholdCircuitCode q raw) =
          some ⟨c.1 + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
            liftOrderedBinaryProgram q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits⟩ := by
    obtain ⟨num, raw, ⟨w, p⟩, hmem, hdec, hread⟩ := htot q
    have hca := circuitAt_of_generated lib code q num raw ⟨w, p⟩ hmem hdec hread
    have hr := readCircuit_liftThresholdCircuitCode q hread
    refine ⟨Encodable.encode (liftThresholdCircuitCode q raw), raw, ?_, Encodable.encodek _, ?_⟩
    · change Encodable.encode (liftThresholdCircuitCode q raw) ∈
        Part.bind ((Nat.Partrec.Code.id.pair code).eval q) cTr.eval
      refine Part.mem_bind_iff.mpr ⟨Nat.pair q num, ?_, ?_⟩
      · have hp_mem : Nat.pair q num ∈ Part.bind (Part.map Nat.pair (Part.some q)) (fun y => Part.map y (code.eval q)) :=
          Part.mem_bind_iff.mpr ⟨Nat.pair q, Part.mem_map _ (Part.mem_some q), Part.mem_map _ hmem⟩
        simpa [Nat.Partrec.Code.eval, Seq.seq, Part.map_eq_map, Part.bind_eq_bind] using hp_mem
      rw [hcTr]
      have hdn : (Encodable.decode (Nat.pair q num) : Option (Nat × Nat)) = some (q, num) := by
        simp [Nat.unpair_pair]
      simp only [hdn, Part.coe_some, Part.bind_some, Part.mem_map_iff]
      refine ⟨Encodable.encode (liftThresholdCircuitCode q raw), ?_, rfl⟩
      show Encodable.encode (liftThresholdCircuitCode q raw) ∈ Part.some _
      dsimp only; rw [hdec]; exact Part.mem_some _
    · generalize hc : circuitAt (V := V) lib code q = c at hca ⊢
      subst hca; exact hr
  have htot' : TotalCircuitCode (V := Unit) (sumLib lib elementaryLib) code' := fun q => by
    obtain ⟨num', raw, h1, h2, h3⟩ := hmem' q; exact ⟨num', liftThresholdCircuitCode q raw, _, h1, h2, h3⟩
  have hca' (q : Nat) :
      let c := circuitAt (V := V) lib code q
      let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
        ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
          ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
      circuitAt (V := Unit) (sumLib lib elementaryLib) code' q =
        ⟨c.1 + gp.maxWidth * frameAddressBits q gp.maxAddressBits,
          liftOrderedBinaryProgram q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits⟩ := by
    obtain ⟨num', raw, h1, h2, h3⟩ := hmem' q
    exact circuitAt_of_generated (sumLib lib elementaryLib) code' q num' _ _ h1 h2 h3
  refine ⟨code', htot', hca', fun hpoly haddr => ?_, fun hsub δ hδ => ?_⟩
  · obtain ⟨e, cut, hbd⟩ := hpoly
    refine ⟨3 * e + 8, max 2 cut, fun q hq => ?_⟩
    have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
    have hqc : cut ≤ q := (le_max_right _ _).trans hq
    obtain ⟨hw, hgc, hst, _⟩ := hbd q hqc
    set B := (q + 1) ^ e
    have hq1 : 3 ≤ q + 1 := by omega
    have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hq_le : q + 1 ≤ (q + 1) ^ (e + 1) := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ q + 1 by omega) (show 1 ≤ e + 1 by omega)
    let c := circuitAt (V := V) lib code q
    let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
      ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
        ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
    have hfold_le : ∀ (xs : List Nat) (m : Nat), (∀ x ∈ xs, x ≤ m) → xs.foldr max 0 ≤ m := by
      intro xs m hx; induction xs with | nil => exact Nat.zero_le _ | cons x rs ih =>
        exact max_le (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hmaxW : gp.maxWidth ≤ B := (hfold_le _ c.1 fun x hx => by
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩; exact s.layout.width_le).trans hw
    have hmaxA : gp.maxAddressBits ≤ B := (hfold_le _ c.1 fun x hx => by
      rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
      rcases List.mem_map.mp hs with ⟨st, hst', rfl⟩
      exact haddr q st hst').trans hw
    have hM_fa : frameAddressBits q gp.maxAddressBits ≤ 7 * (q + 1) ^ (e + 1) := by
      unfold frameAddressBits
      have hB_le : B ≤ (q + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow_ok (k : Nat) (hk : k ≤ 3 * e + 8) : (q + 1) ^ k ≤ (q + 1) ^ (3 * e + 8) :=
      Nat.pow_le_pow_right (by omega) hk
    have h7 : 7 ≤ (q + 1) ^ 2 := by nlinarith
    have h100 : 100 ≤ (q + 1) ^ 5 := by
      have : (q + 1) ^ 5 = (q + 1) ^ 2 * (q + 1) ^ 2 * (q + 1) := by ring
      have hw' : c.1 ≤ (q + 1) ^ e := hw
      have hgc' : c.2.gateCount ≤ (q + 1) ^ e := hgc
      have hB_eq : B = (q + 1) ^ e := rfl
      nlinarith
    have hfa_pow : frameAddressBits q gp.maxAddressBits ≤ (q + 1) ^ (e + 3) :=
      hM_fa.trans ((Nat.mul_le_mul_right _ h7).trans_eq (by ring))
    have hspec := liftOrderedBinaryProgram_spec q gp (fun s hs => by
      rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; rfl)
    have hgp_gc : gp.gateCount = c.2.gateCount := by simp [gp, GateQueryProgram.gateCount, Program.gateCount, Function.comp_def]
    have hgp_rd : gp.rounds = c.2.stages.length := by simp [gp, GateQueryProgram.rounds]
    rw [hca' q]
    refine ⟨?_, ?_, ?_, fun t ht => ?_⟩
    · change c.1 + gp.maxWidth * frameAddressBits q gp.maxAddressBits ≤ (q + 1) ^ (3 * e + 8)
      have h1 : gp.maxWidth * frameAddressBits q gp.maxAddressBits ≤ (q + 1) ^ (2 * e + 3) :=
        (Nat.mul_le_mul hmaxW hfa_pow).trans_eq (by dsimp [B]; rw [← pow_add]; congr 1; omega)
      have h2 := hpow_ok e (by omega)
      have h3 := hpow_ok (2 * e + 3) (by omega)
      have h4 : (q + 1) ^ (3 * e + 8) = (q + 1) * (q + 1) ^ (3 * e + 7) := by rw [← pow_succ']
      have h5 := Nat.pow_le_pow_right (show 1 ≤ q + 1 by omega) (show 2 * e + 3 ≤ 3 * e + 7 by omega)
      have h6 := Nat.pow_le_pow_right (show 1 ≤ q + 1 by omega) (show e ≤ 3 * e + 7 by omega)
      have hw' : c.1 ≤ (q + 1) ^ e := hw
      have hgc' : c.2.gateCount ≤ (q + 1) ^ e := hgc
      have hB_eq : B = (q + 1) ^ e := rfl
      nlinarith
    · change (liftOrderedBinaryProgram q gp _ _).gateCount ≤ (q + 1) ^ (3 * e + 8)
      rw [hspec.2.2.2.2.1, hgp_gc]
      have hsum_le : ∀ (xs : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) c.1)),
          (∀ s ∈ xs, s ∈ gp.stages) →
          (xs.map fun s => s.layout.width * (2 * q + 2 * s.layout.addressBits + 1)).sum ≤
            xs.length * (B * (q + 1) ^ (e + 3)) := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons s rs ih =>
          have hs := hxs s List.mem_cons_self
          have hw1 : s.layout.width ≤ B := (gp.width_le_maxWidth s hs).trans hmaxW
          have ha1 : 2 * q + 2 * s.layout.addressBits + 1 ≤ (q + 1) ^ (e + 3) := by
            have := gp.addressBits_le_maxAddressBits s hs
            exact (show 2 * q + 2 * s.layout.addressBits + 1 ≤ frameAddressBits q gp.maxAddressBits by
              unfold frameAddressBits; omega).trans hfa_pow
          have hterm := Nat.mul_le_mul hw1 ha1
          have ihr := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul rs.length 1, one_mul, Nat.add_comm (rs.length * _)]
          exact Nat.add_le_add hterm ihr
      have hhs := hsum_le gp.stages (fun _ h => h)
      have hbig : gp.stages.length * (B * (q + 1) ^ (e + 3)) ≤ (q + 1) ^ (3 * e + 3) := by
        have : gp.stages.length ≤ B := by simpa [gp] using hst
        exact (Nat.mul_le_mul this (Nat.mul_le_mul_right _ le_rfl)).trans_eq
          (by dsimp [B]; rw [← pow_add, ← pow_add]; congr 1; omega)
      have hstep1 : (q + 1) ^ (3 * e + 3) ≤ (q + 1) ^ (3 * e + 7) := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep2 : B ≤ (q + 1) ^ (3 * e + 7) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : (q + 1) ^ (3 * e + 8) = (q + 1) * (q + 1) ^ (3 * e + 7) := by rw [← pow_succ']
      have hw' : c.1 ≤ (q + 1) ^ e := hw
      have hgc' : c.2.gateCount ≤ (q + 1) ^ e := hgc
      have hB_eq : B = (q + 1) ^ e := rfl
      nlinarith
    · change (liftOrderedBinaryProgram q gp _ _).stages.length ≤ (q + 1) ^ (3 * e + 8)
      rw [hspec.1, hgp_rd]; exact hst.trans (hpow_ok e (by omega))
    · have ht' : t < gp.stages.length := Nat.lt_of_lt_of_eq ht hspec.1
      obtain ⟨_, hb', hc'⟩ := hspec.2.2.2.1 t ht'
      have hfa_t : frameAddressBits q (gp.stages[t]'ht').layout.addressBits ≤ (q + 1) ^ (e + 3) := by
        have := gp.addressBits_le_maxAddressBits _ (List.getElem_mem ht')
        exact (show frameAddressBits q _ ≤ frameAddressBits q gp.maxAddressBits by
          unfold frameAddressBits; omega).trans hfa_pow
      have hstep : (q + 1) ^ (e + 3) * (q + 1) ^ 5 ≤ (q + 1) ^ (3 * e + 8) := by
        rw [← pow_add]; exact hpow_ok _ (by omega)
      have hmul : 100 * (q + 1) ^ (e + 3) ≤ (q + 1) ^ (3 * e + 8) := by nlinarith
      have hpos : 1 ≤ (q + 1) ^ (e + 3) := Nat.one_le_pow _ _ (by omega)
      refine ⟨?_, ?_⟩
      · change ((liftOrderedBinaryProgram q gp _ _).stage t).budget thresholdVerifierLibrary ≤ _; rw [hb']; omega
      · change ((liftOrderedBinaryProgram q gp _ _).stage t).clock thresholdVerifierLibrary ≤ _; rw [hc']; omega
  · obtain ⟨cut, hbd⟩ := hsub δ hδ
    refine ⟨cut, fun q hq => ?_⟩
    rw [hca' q]
    let c := circuitAt (V := V) lib code q
    let gp : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) c.1 :=
      ⟨c.2.input, c.2.prepare, c.2.stages.map fun s =>
        ⟨s.layout, binaryCutDecode (2 ^ q - 1) s.layout.addressBits, s.gates⟩, c.2.output⟩
    have hspec := liftOrderedBinaryProgram_spec q gp
      (fun s hs => by rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; rfl)
    have hle : ((liftOrderedBinaryProgram q gp gp.width_le_maxWidth gp.addressBits_le_maxAddressBits).paidRounds : ℝ) ≤
        (c.2.stages.length : ℝ) := by
      exact_mod_cast hspec.2.2.1.trans_eq (by simp [gp, GateQueryProgram.rounds])
    have hlog : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
    exact (mul_le_mul_of_nonneg_right hle hlog).trans (hbd q hq)

end UniformThresholdLift

end NPOracle.OracleDiagonal.QuantumReplace