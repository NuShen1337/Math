import Theoretical.LocalCert.LocalCertComplexityModel
import Theoretical.LocalCert.LocalCertBHZ
import Theoretical.Machines.Core.FixedBatchAdvice
import Theoretical.Hierarchy.Advice.UniformPaddedBatch
import Theoretical.Hierarchy.Advice.UniformSATCheck
import Theoretical.Witness.MultiRoundSimTM
import Theoretical.Hierarchy.Advice.RandomQueryBatch
import Theoretical.Hierarchy.Advice.RandomQueryClosure
import Theoretical.Hierarchy.Advice.PrefixZeroError
import Theoretical.Hierarchy.Advice.PrefixSecondLevel
import Theoretical.Machines.SAT.RawSATBatch
import Theoretical.Machines.BitOracle.BitOracleReplayTM
import Theoretical.Machines.BitOracle.BitDigits

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution
  SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue TodaExistential.Timed
  H2Lowness H2Closure RandomQuery BatchAdvice PrefixSearch
  MultiRoundSim

section CombHelpers

/-- Flatten a 4-tuple of bounded indices in right-associated `finProdFinEquiv` order,
matching three nested calls to `AdaptiveSATBlocks.readTable`. -/
private def slotEquiv (a b c d : Nat) :
    (Fin a × Fin b × Fin c × Fin d) ≃ Fin (a * (b * (c * d))) :=
  (Equiv.prodCongrRight fun _ =>
    (Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv).trans finProdFinEquiv

private theorem readTable3_eq {a b c d : Nat} (t : Transcript (a * (b * (c * d))))
    (i : Fin a) (j : Fin b) (k : Fin c) (u : Fin d) :
    AdaptiveSATBlocks.readTable
      (AdaptiveSATBlocks.readTable
        (AdaptiveSATBlocks.readTable t i) j) k u =
      t (slotEquiv a b c d (i, j, k, u)) := by
  simp only [AdaptiveSATBlocks.readTable, slotEquiv, Equiv.trans_apply, Equiv.prodCongrRight_apply]

private theorem sum_ite_const {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (k : Nat) :
    (∑ x : α, if P x then k else 0) = eventCount α P * k := by
  classical
  simp only [eventCount, Finset.card_filter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]

private theorem eventCount_fst {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) :
    eventCount (α × β) (fun p => P p.1) = eventCount α P * Fintype.card β := by
  classical
  rw [eventCount_pair (P := fun p : α × β => P p.1)]
  have hc (a : α) : eventCount β (fun _ => P a) = if P a then Fintype.card β else 0 := by
    by_cases h : P a <;> simp [eventCount, h]
  simp only [hc]
  exact sum_ite_const P (Fintype.card β)

private theorem eventCount_snd {α β : Type} [Fintype α] [Fintype β] (P : β → Prop) :
    eventCount (α × β) (fun p => P p.2) = Fintype.card α * eventCount β P := by
  rw [← eventCount_equiv (Equiv.prodComm β α)]
  exact (eventCount_fst P).trans (Nat.mul_comm _ _)

private theorem eventCount_prod_and {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    eventCount (α × β) (fun p => P p.1 ∧ Q p.2) = eventCount α P * eventCount β Q := by
  classical
  rw [eventCount_pair (P := fun p : α × β => P p.1 ∧ Q p.2)]
  have hc (a : α) : eventCount β (fun b => P a ∧ Q b) = if P a then eventCount β Q else 0 := by
    by_cases h : P a <;> simp [eventCount, h]
  simp only [hc]
  exact sum_ite_const P (eventCount β Q)

private theorem eventCount_coord {m : Nat} {α : Type} [Fintype α] (i : Fin m) (P : α → Prop) :
    eventCount (Fin m → α) (fun f => P (f i)) * Fintype.card α =
      eventCount α P * Fintype.card (Fin m → α) := by
  let e : (α × ({j : Fin m // j ≠ i} → α)) ≃ (Fin m → α) :=
    { toFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
      invFun := fun f => (f i, fun j => f j.1)
      left_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun f => funext fun j => by by_cases hj : j = i <;> simp [hj] }
  rw [← eventCount_equiv e, ← Fintype.card_congr e]
  have heq : (fun p : α × ({j : Fin m // j ≠ i} → α) => P (e p i)) = fun p => P p.1 :=
    funext fun p => by simp [e]
  rw [heq, eventCount_fst, Fintype.card_prod]
  ring

private def allWordsLen : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWordsLen n).map (false :: ·) ++ (allWordsLen n).map (true :: ·)

private theorem mem_allWordsLen : ∀ {n : Nat} {w : List Bool}, w.length = n → w ∈ allWordsLen n
  | 0, [], _ => by simp [allWordsLen]
  | n + 1, b :: ws, h => by
      have hw : ws.length = n := Nat.succ.inj h
      cases b <;> simp [allWordsLen, mem_allWordsLen hw]

private def wordsLe (N : Nat) : Finset (List Bool) :=
  (Finset.range (N + 1)).biUnion fun k => (allWordsLen k).toFinset

private theorem mem_wordsLe {N : Nat} {w : List Bool} (h : w.length ≤ N) : w ∈ wordsLe N :=
  Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le h),
    List.mem_toFinset.mpr (mem_allWordsLen rfl)⟩

private theorem eventCount_partition_words {α : Type} [Fintype α] {N : Nat}
    (f : α → List Bool) (hf : ∀ a, (f a).length ≤ N) (P : α → Prop) :
    eventCount α P = ∑ y ∈ wordsLe N, eventCount α (fun a => f a = y ∧ P a) := by
  classical
  simp only [eventCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact (h (mem_wordsLe (hf a))).elim

private theorem majority_eq_of_few_errors {k : Nat} (f : Fin (2 * k) → Bool) (b : Bool)
    (h : repetitionErrors (fun i : Fin (2 * k) => f i ≠ b) id < k) :
    decide (k < ∑ i : Fin (2 * k), if f i then 1 else 0) = b := by
  classical
  have hcomp : (∑ i : Fin (2 * k), if f i ≠ b then 1 else 0) +
      (∑ i : Fin (2 * k), if f i = b then 1 else 0) = 2 * k := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _ : Fin (2 * k), (1 : Nat) :=
          Finset.sum_congr rfl fun i _ => by by_cases he : f i = b <;> simp [he]
      _ = 2 * k := by simp
  have herr : (∑ i : Fin (2 * k), if f i ≠ b then 1 else 0) < k := by
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun i _ => ?_) h
    change (if f i ≠ b then 1 else 0) = indicator (f i ≠ b) 1
    by_cases he : f i ≠ b <;> simp [indicator, he]
  cases b
  · have heq : (∑ i : Fin (2 * k), if f i = true then 1 else 0) =
        ∑ i : Fin (2 * k), if f i ≠ false then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by cases f i <;> simp
    rw [heq]; exact decide_eq_false (by omega)
  · exact decide_eq_true (by omega)

private theorem majority_error_iff {k c : Nat} (g : Transcript c → Bool) (b : Bool) (s : Nat)
    (hk : k = 6 * s)
    (hg : 3 * eventCount (Transcript c) (fun r => g r ≠ b) ≤ Fintype.card (Transcript c)) :
    2 ^ s * eventCount (Transcript (2 * k * c))
        (fun rs => decide (k < ∑ i : Fin (2 * k), if g (AdaptiveSATBlocks.readTable rs i) then 1 else 0) ≠ b) ≤
      Fintype.card (Transcript (2 * k * c)) := by
  subst hk
  rw [← eventCount_equiv (tableEquiv (2 * (6 * s)) c), ← Fintype.card_congr (tableEquiv (2 * (6 * s)) c)]
  refine (Nat.mul_le_mul_left (2 ^ s) (eventCount_mono
    (Q := fun rs : Fin (2 * (6 * s)) → Transcript c => 6 * s ≤ repetitionErrors (fun r => g r ≠ b) rs)
    fun rs hne => ?_)).trans (majority_error_pow_two (fun r => g r ≠ b) s hg)
  by_contra hlt
  have hlt' : repetitionErrors (fun i : Fin (2 * (6 * s)) => g (rs i) ≠ b) id < 6 * s := by
    simpa [repetitionErrors] using Nat.lt_of_not_ge hlt
  have heq := majority_eq_of_few_errors (fun i => g (rs i)) b hlt'
  simp only [readTable_tableEquiv] at hne
  exact hne heq

end CombHelpers

section RSRTwoSidedAdvice

private theorem unary_weight_le {K m : Nat} (hm : m ≤ K) :
    (∑ i : Fin K, if decide (i.val < m) = true then 1 else 0) = m := by
  rw [← Finset.card_filter]
  calc (Finset.univ.filter fun i : Fin K => decide (i.val < m) = true).card
      = ((Finset.univ.filter fun i : Fin K => decide (i.val < m) = true).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range m).card := by
          congr 1; ext a
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq, Finset.mem_range]
          exact ⟨fun ⟨i, hi, hia⟩ => hia ▸ hi, fun ha => ⟨⟨a, Nat.lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
    _ = m := Finset.card_range m

private theorem rsr_counts_of_len {f : Nat → Nat}
    (hf : Counts (id : List Bool → List Bool) (fun w => f w.length))
    {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n) :
    Counts s (fun z => f (n z)) :=
  (hf.pull (fun z => List.replicate (n z) true) hn).eq fun z => by
    simp only [List.length_replicate]

private theorem rsr_ask_length_le (R : NonAdaptiveRSRSpec) {Bq : Polynomial Nat}
    (hBq : ∀ z : Rows R.count, (R.ask z.1.1 z.1.2 z.2).length ≤ Bq.eval (rowInput R.seedWord R.count z).length)
    (w : List Bool) (r : Transcript (R.coins w.length)) (j : Fin (R.slots w.length)) :
    (R.ask w r j).length ≤ Bq.eval (R.slots w.length + (2 * w.length + 1 + R.coins w.length)) := by
  refine (hBq ⟨⟨w, r⟩, j⟩).trans (nat_polynomial_eval_monotone Bq ?_)
  simp only [rowInput, NonAdaptiveRSRSpec.seedWord, frame, List.length_append,
    ThresholdEncoding.unary_length, List.length_ofFn]
  have := j.isLt
  omega

private def rsrMaxAsk (R : NonAdaptiveRSRSpec) (Bq : Polynomial Nat) (n : Nat) : Nat :=
  Bq.eval (R.slots n + (2 * n + 1 + R.coins n))

private def rsrK2 (R : NonAdaptiveRSRSpec) (n : Nat) : Nat :=
  6 * (8 + 96 * R.slots n)

private def rsrRep2 (R : NonAdaptiveRSRSpec) (n : Nat) : Nat :=
  2 * rsrK2 R n

private def rsrTotSlots (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) : Nat :=
  96 * (R.slots n * (rsrRep2 R n * PaddedBatch.slots A (rsrMaxAsk R Bq n)))

private def rsrTapeLen (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) : Nat :=
  96 * R.coins n + rsrRep2 R n * A.coins.eval (rsrMaxAsk R Bq n)

private def rsrNumTapes (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) : Nat :=
  adviceTapeCount n (rsrTotSlots R A Bq n)

private def rsrAdvLen (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) : Nat :=
  let t := rsrNumTapes R A Bq n
  t * rsrTotSlots R A Bq n + t * rsrTapeLen R A Bq n

private noncomputable def rsrProofLen (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) : Nat :=
  let t := rsrNumTapes R A Bq n
  let Q := rsrTotSlots R A Bq n
  t * Q + t * (96 * (R.slots n * (rsrRep2 R n * (PaddedBatch.slots A (rsrMaxAsk R Bq n) *
    PaddedBatch.width A (rsrMaxAsk R Bq n)))))

private noncomputable def rsrEvalOut (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) (x : Transcript n)
    (tape : Transcript (rsrTapeLen R A Bq n))
    (ans : Transcript (rsrTotSlots R A Bq n)) : Bool :=
  let w := List.ofFn x
  let N := rsrMaxAsk R Bq n
  let sp := readPair (m := 96 * R.coins n) (n := rsrRep2 R n * A.coins.eval N) tape
  decide (48 < ∑ a : Fin 96,
    let ra0 : Transcript (R.coins n) := AdaptiveSATBlocks.readTable sp.1 a
    let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
    let replies : Transcript (R.slots w.length) := fun j =>
      let j0 : Fin (R.slots n) := ⟨j.val, by simpa only [w, List.length_ofFn] using j.isLt⟩
      let qj := R.ask w ra j
      decide (rsrK2 R n < ∑ c : Fin (rsrRep2 R n),
        let tc := AdaptiveSATBlocks.readTable sp.2 c
        let bits := AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable ans a) j0) c
        if (PaddedBatch.simulator A N).output qj tc bits then 1 else 0)
    if R.post w ra replies then 1 else 0)

private noncomputable def rsrAdvTest (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (n : Nat) (x : Transcript n)
    (adv : Transcript (rsrAdvLen R A Bq n)) (guess : Bool)
    (proof : Transcript (rsrProofLen R A Bq n)) : Bool :=
  let w := List.ofFn x
  let N := rsrMaxAsk R Bq n
  let t := rsrNumTapes R A Bq n
  let Q := rsrTotSlots R A Bq n
  let sA := PaddedBatch.slots A N
  let wA := PaddedBatch.width A N
  let aSp := readPair (m := t * Q) (n := t * rsrTapeLen R A Bq n) adv
  let pSp := readPair (m := t * Q) (n := t * (96 * (R.slots n * (rsrRep2 R n * (sA * wA))))) proof
  let thresh := ∑ idx : Fin (t * Q), if aSp.1 idx then 1 else 0
  let yes := ∑ idx : Fin (t * Q), if pSp.1 idx then 1 else 0
  let allTruth := (List.ofFn fun i : Fin t =>
    let tape := AdaptiveSATBlocks.readTable aSp.2 i
    let tsp := readPair (m := 96 * R.coins n) (n := rsrRep2 R n * A.coins.eval N) tape
    let chkI := AdaptiveSATBlocks.readTable pSp.1 i
    let witI := AdaptiveSATBlocks.readTable pSp.2 i
    (List.ofFn fun a : Fin 96 =>
      let ra0 := AdaptiveSATBlocks.readTable tsp.1 a
      let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
      let chkA := AdaptiveSATBlocks.readTable chkI a
      let witA := AdaptiveSATBlocks.readTable witI a
      (List.ofFn fun j0 : Fin (R.slots n) =>
        let j : Fin (R.slots w.length) := ⟨j0.val, by simpa only [w, List.length_ofFn] using j0.isLt⟩
        let qj := R.ask w ra j
        let chkJ := AdaptiveSATBlocks.readTable chkA j0
        let witJ := AdaptiveSATBlocks.readTable witA j0
        (List.ofFn fun c : Fin (rsrRep2 R n) =>
          let tc := AdaptiveSATBlocks.readTable tsp.2 c
          let chkC := AdaptiveSATBlocks.readTable chkJ c
          let witC := AdaptiveSATBlocks.readTable witJ c
          (List.ofFn fun u : Fin sA =>
            !(chkC u) || (paddedCircuit wA (PaddedBatch.query A N qj tc u)).eval
              (AdaptiveSATBlocks.readTable witC u)).all id).all id).all id).all id).all id
  let corr := ∑ i : Fin t,
    if rsrEvalOut R A Bq n x (AdaptiveSATBlocks.readTable aSp.2 i)
        (AdaptiveSATBlocks.readTable pSp.1 i) == guess then 1 else 0
  allTruth && decide (thresh ≤ yes) && decide (t < 2 * corr)

private theorem rsr_adv_sizes (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (hcR : Counts (id : List Bool → List Bool) (fun w => R.coins w.length))
    (hsR : Counts (id : List Bool → List Bool) (fun w => R.slots w.length))
    {X : Type} {s : X → List Bool} {n : X → Nat} (hn : Counts s n) :
    Counts s (fun z => rsrAdvLen R A Bq (n z)) ∧ Counts s (fun z => rsrProofLen R A Bq (n z)) := by
  have hc := rsr_counts_of_len hcR hn
  have hq := rsr_counts_of_len hsR hn
  have hN : Counts s (fun z => rsrMaxAsk R Bq (n z)) :=
    (hq.add ((((Counts.constant s 2).mul hn).add (Counts.constant s 1)).add hc)).eval Bq
  have hk2 : Counts s (fun z => rsrK2 R (n z)) :=
    (Counts.constant s 6).mul ((Counts.constant s 8).add ((Counts.constant s 96).mul hq))
  have hr2 : Counts s (fun z => rsrRep2 R (n z)) := (Counts.constant s 2).mul hk2
  have hsA : Counts s (fun z => PaddedBatch.slots A (rsrMaxAsk R Bq (n z))) :=
    (hN.eval A.time).add (Counts.constant s 1)
  have hcA : Counts s (fun z => A.coins.eval (rsrMaxAsk R Bq (n z))) := hN.eval A.coins
  have hwA : Counts s (fun z => PaddedBatch.width A (rsrMaxAsk R Bq (n z))) :=
    (((((Counts.constant s 2).mul hN).add (Counts.constant s 1)).add hcA).add
      ((hN.eval A.time).mul (Counts.constant s (BitOracleReplace.pushBound A.machine))))
  have hQ : Counts s (fun z => rsrTotSlots R A Bq (n z)) :=
    (Counts.constant s 96).mul (hq.mul (hr2.mul hsA))
  have hTL : Counts s (fun z => rsrTapeLen R A Bq (n z)) :=
    ((Counts.constant s 96).mul hc).add (hr2.mul hcA)
  have ht : Counts s (fun z => rsrNumTapes R A Bq (n z)) :=
    ((Counts.constant s 4800).mul (hn.add (Counts.constant s 1))).mul ((hQ.mul hQ).same fun _ => (sq _).symm)
  exact ⟨(ht.mul hQ).add (ht.mul hTL),
    (ht.mul hQ).add (ht.mul ((Counts.constant s 96).mul (hq.mul (hr2.mul (hsA.mul hwA)))))⟩

private theorem rsr_ask_writer (R : NonAdaptiveRSRSpec) (hR : R.Clocked)
    {Y : Type} {sy : Y → List Bool} {ny : Y → Nat}
    (wy : ∀ y, Transcript (ny y)) (ray : ∀ y, Transcript (R.coins (ny y)))
    (jy : ∀ y, Fin (R.slots (ny y)))
    (hwy : Writes sy (fun y => List.ofFn (wy y)))
    (hray : Writes sy (fun y => List.ofFn (ray y)))
    (hjy : Counts sy (fun y => (jy y).val)) :
    Writes sy (fun y => R.ask (List.ofFn (wy y))
      (fun k => ray y ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
      ⟨(jy y).val, by simpa only [List.length_ofFn] using (jy y).isLt⟩) := by
  have hseed : Writes sy (fun y => frame (List.ofFn (wy y))
      (List.ofFn fun k : Fin (R.coins (List.ofFn (wy y)).length) =>
        ray y ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)) :=
    hwy.pair (hray.eq fun y => List.ext_getElem (by simp only [List.length_ofFn]) fun i hi _ => by
      simp only [List.getElem_ofFn])
  have hfin : Writes sy (fun y => rowInput R.seedWord R.count
      ⟨⟨List.ofFn (wy y), fun k => ray y ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩⟩,
        ⟨(jy y).val, by simpa only [NonAdaptiveRSRSpec.count, List.length_ofFn] using (jy y).isLt⟩⟩) :=
    (hjy.unary.append hseed).eq fun _ => rfl
  exact hR.2.2.1.pull (fun y =>
    ⟨⟨List.ofFn (wy y), fun k => ray y ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩⟩,
      ⟨(jy y).val, by simpa only [NonAdaptiveRSRSpec.count, List.length_ofFn] using (jy y).isLt⟩⟩) hfin

private theorem rsr_adv_allTruth (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (hR : R.Clocked)
    (hBq : ∀ z : Rows R.count, (R.ask z.1.1 z.1.2 z.2).length ≤ Bq.eval (rowInput R.seedWord R.count z).length)
    {X : Type} {s : X → List Bool} {n : X → Nat}
    (x : ∀ z, Transcript (n z)) (adv : ∀ z, Transcript (rsrAdvLen R A Bq (n z)))
    (proof : ∀ z, Transcript (rsrProofLen R A Bq (n z)))
    (hc : Counts s (fun z => R.coins (n z))) (hq : Counts s (fun z => R.slots (n z)))
    (hN : Counts s (fun z => rsrMaxAsk R Bq (n z))) (hr2 : Counts s (fun z => rsrRep2 R (n z)))
    (hsA : Counts s (fun z => PaddedBatch.slots A (rsrMaxAsk R Bq (n z))))
    (hcA : Counts s (fun z => A.coins.eval (rsrMaxAsk R Bq (n z))))
    (hwA : Counts s (fun z => PaddedBatch.width A (rsrMaxAsk R Bq (n z))))
    (hQ : Counts s (fun z => rsrTotSlots R A Bq (n z)))
    (hTL : Counts s (fun z => rsrTapeLen R A Bq (n z)))
    (ht : Counts s (fun z => rsrNumTapes R A Bq (n z)))
    (hWrow : Counts s (fun z => 96 * (R.slots (n z) * (rsrRep2 R (n z) *
      (PaddedBatch.slots A (rsrMaxAsk R Bq (n z)) * PaddedBatch.width A (rsrMaxAsk R Bq (n z)))))))
    (hx : Writes s (fun z => List.ofFn (x z)))
    (hTapes : Writes s (fun z => List.ofFn (readPair (adv z)).2))
    (hChkAll : Writes s (fun z => List.ofFn (readPair (proof z)).1))
    (hWitAll : Writes s (fun z => List.ofFn (readPair (proof z)).2)) :
    Tests s (fun z =>
      let N := rsrMaxAsk R Bq (n z)
      let t := rsrNumTapes R A Bq (n z)
      let sA := PaddedBatch.slots A N
      let wA := PaddedBatch.width A N
      (List.ofFn fun i : Fin t =>
        let tsp := readPair (m := 96 * R.coins (n z)) (n := rsrRep2 R (n z) * A.coins.eval N)
          (AdaptiveSATBlocks.readTable (readPair (adv z)).2 i)
        let chkI := AdaptiveSATBlocks.readTable (readPair (proof z)).1 i
        let witI := AdaptiveSATBlocks.readTable (readPair (proof z)).2 i
        (List.ofFn fun a : Fin 96 =>
          let ra0 := AdaptiveSATBlocks.readTable tsp.1 a
          let ra : Transcript (R.coins (List.ofFn (x z)).length) :=
            fun k => ra0 ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩
          (List.ofFn fun j0 : Fin (R.slots (n z)) =>
            let qj := R.ask (List.ofFn (x z)) ra ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩
            (List.ofFn fun c : Fin (rsrRep2 R (n z)) =>
              let tc := AdaptiveSATBlocks.readTable tsp.2 c
              (List.ofFn fun u : Fin sA =>
                !(AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable chkI a) j0) c u) ||
                (paddedCircuit wA (PaddedBatch.query A N qj tc u)).eval
                  (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
                    (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable witI a) j0) c) u)).all id).all id).all id).all id).all id) := by
  let tF (z : X) := rsrNumTapes R A Bq (n z)
  refine Tests.allBits ht _ ?_
  let s1 := rowInput s tF
  let F96 (_ : Rows tF) := 96
  have colI := Counts.column s tF
  have hTapeI := Writes.subrow (m := fun v : Rows tF => tF v.1) (hTL.row tF) (hTapes.row tF) (fun v => v.2) colI
  have hChkI := Writes.subrow (m := fun v : Rows tF => tF v.1) (hQ.row tF) (hChkAll.row tF) (fun v => v.2) colI
  have hWitI := Writes.subrow (m := fun v : Rows tF => tF v.1) (hWrow.row tF) (hWitAll.row tF) (fun v => v.2) colI
  obtain ⟨hRsI, hTsI⟩ := Writes.blocks (n := fun v : Rows tF => rsrRep2 R (n v.1) * A.coins.eval (rsrMaxAsk R Bq (n v.1)))
    ((Counts.constant s1 96).mul (hc.row tF)) hTapeI
  refine Tests.allBits (Counts.constant s1 96) _ ?_
  let s2 := rowInput s1 F96
  let FJ (v : Rows F96) := R.slots (n v.1.1)
  have colA := Counts.column s1 F96
  have hRa := Writes.subrow (m := fun _ : Rows F96 => 96) ((hc.row tF).row F96) (hRsI.row F96) (fun v => v.2) colA
  have hChkA := Writes.subrow (m := fun _ : Rows F96 => 96)
    (((hq.mul (hr2.mul hsA)).row tF).row F96) (hChkI.row F96) (fun v => v.2) colA
  have hWitA := Writes.subrow (m := fun _ : Rows F96 => 96)
    (((hq.mul (hr2.mul (hsA.mul hwA))).row tF).row F96) (hWitI.row F96) (fun v => v.2) colA
  refine Tests.allBits ((hq.row tF).row F96) _ ?_
  let s3 := rowInput s2 FJ
  let FC (v : Rows FJ) := rsrRep2 R (n v.1.1.1)
  have colJ := Counts.column s2 FJ
  have hQj := rsr_ask_writer R hR (fun v : Rows FJ => x v.1.1.1)
    (fun v => AdaptiveSATBlocks.readTable (readPair (AdaptiveSATBlocks.readTable (readPair (adv v.1.1.1)).2 v.1.1.2)).1 v.1.2)
    (fun v => v.2) (((hx.row tF).row F96).row FJ) (hRa.row FJ) colJ
  have hChkJ := Writes.subrow (m := fun v : Rows FJ => FJ v.1)
    ((((hr2.mul hsA).row tF).row F96).row FJ) (hChkA.row FJ) (fun v => v.2) colJ
  have hWitJ := Writes.subrow (m := fun v : Rows FJ => FJ v.1)
    ((((hr2.mul (hsA.mul hwA)).row tF).row F96).row FJ) (hWitA.row FJ) (fun v => v.2) colJ
  refine Tests.allBits (((hr2.row tF).row F96).row FJ) _ ?_
  let s4 := rowInput s3 FC
  let FU (v : Rows FC) := PaddedBatch.slots A (rsrMaxAsk R Bq (n v.1.1.1.1))
  have colC := Counts.column s3 FC
  have hTc := Writes.subrow (m := fun v : Rows FC => FC v.1)
    ((((hcA.row tF).row F96).row FJ).row FC) (((hTsI.row F96).row FJ).row FC) (fun v => v.2) colC
  have hChkC := Writes.subrow (m := fun v : Rows FC => FC v.1)
    ((((hsA.row tF).row F96).row FJ).row FC) (hChkJ.row FC) (fun v => v.2) colC
  have hWitC := Writes.subrow (m := fun v : Rows FC => FC v.1)
    (((((hsA.mul hwA).row tF).row F96).row FJ).row FC) (hWitJ.row FC) (fun v => v.2) colC
  refine Tests.allBits ((((hsA.row tF).row F96).row FJ).row FC) _ ?_
  have colU := Counts.column s4 FU
  have hBit := Tests.digit (hChkC.row FU) (fun v => v.2) colU
  have hWitU := Writes.subrow (m := fun v : Rows FU => FU v.1)
    (((((hwA.row tF).row F96).row FJ).row FC).row FU) (hWitC.row FU) (fun v => v.2) colU
  have hN5 : Counts (rowInput s4 FU) (fun v => rsrMaxAsk R Bq (n v.1.1.1.1.1)) :=
    ((((hN.row tF).row F96).row FJ).row FC).row FU
  have hQsat := PaddedBatch.query_writer A hN5 ((hQj.row FC).row FU) _ (hTc.row FU) (fun v => v.2) colU
  have hSat := SATPorts.padded_writer hQsat _ hWitU fun v =>
    PaddedBatch.query_bound A _ _ ((rsr_ask_length_le R hBq _ _ _).trans (by simp [rsrMaxAsk])) _ _
  exact hBit.not.or hSat

private theorem rsr_replies_writer (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (hR : R.Clocked)
    {Z : Type} {sz : Z → List Bool} {nz : Z → Nat}
    (xz : ∀ z, Transcript (nz z))
    (raz : ∀ z, Transcript (R.coins (nz z)))
    (tsz : ∀ z, Transcript (rsrRep2 R (nz z) * A.coins.eval (rsrMaxAsk R Bq (nz z))))
    (chkaz : ∀ z, Transcript (R.slots (nz z) * (rsrRep2 R (nz z) * PaddedBatch.slots A (rsrMaxAsk R Bq (nz z)))))
    (hq : Counts sz (fun z => R.slots (nz z)))
    (hN : Counts sz (fun z => rsrMaxAsk R Bq (nz z)))
    (hk2 : Counts sz (fun z => rsrK2 R (nz z))) (hr2 : Counts sz (fun z => rsrRep2 R (nz z)))
    (hsA : Counts sz (fun z => PaddedBatch.slots A (rsrMaxAsk R Bq (nz z))))
    (hcA : Counts sz (fun z => A.coins.eval (rsrMaxAsk R Bq (nz z))))
    (hxz : Writes sz (fun z => List.ofFn (xz z)))
    (hraz : Writes sz (fun z => List.ofFn (raz z)))
    (htsz : Writes sz (fun z => List.ofFn (tsz z)))
    (hchkaz : Writes sz (fun z => List.ofFn (chkaz z))) :
    Writes sz (fun z => List.ofFn fun j : Fin (R.slots (List.ofFn (xz z)).length) =>
      decide (rsrK2 R (nz z) < ∑ c : Fin (rsrRep2 R (nz z)),
        if (PaddedBatch.simulator A (rsrMaxAsk R Bq (nz z))).output
          (R.ask (List.ofFn (xz z))
            (fun k => raz z ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩) j)
          (AdaptiveSATBlocks.readTable (tsz z) c)
          (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (chkaz z)
            ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩) c) then 1 else 0)) := by
  let FJ (z : Z) := R.slots (List.ofFn (xz z)).length
  have hq2 : Counts sz FJ := hq.same fun z => by simp only [FJ, List.length_ofFn]
  let replyBit (z : Z) (j : Fin (FJ z)) : Bool :=
    decide (rsrK2 R (nz z) < ∑ c : Fin (rsrRep2 R (nz z)),
      if (PaddedBatch.simulator A (rsrMaxAsk R Bq (nz z))).output
        (R.ask (List.ofFn (xz z))
          (fun k => raz z ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩) j)
        (AdaptiveSATBlocks.readTable (tsz z) c)
        (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (chkaz z)
          ⟨j.val, by have := j.isLt; simp only [FJ, List.length_ofFn] at this; exact this⟩) c) then 1 else 0)
  refine Writes.digits hq2 replyBit ?_
  let s3 := rowInput sz FJ
  let FC (v : Rows FJ) := rsrRep2 R (nz v.1)
  have colJ := Counts.column sz FJ
  let jCast (v : Rows FJ) : Fin (R.slots (nz v.1)) :=
    ⟨v.2.val, by have := v.2.isLt; simp only [FJ, List.length_ofFn] at this; exact this⟩
  have hQj : Writes s3 (fun v => R.ask (List.ofFn (xz v.1))
      (fun k => raz v.1 ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩) v.2) :=
    (rsr_ask_writer R hR (fun v : Rows FJ => xz v.1) (fun v => raz v.1) jCast
      (hxz.row FJ) (hraz.row FJ) colJ).eq fun _ => rfl
  have hChkJ := Writes.subrow (m := fun v : Rows FJ => R.slots (nz v.1))
    ((hr2.mul hsA).row FJ) (hchkaz.row FJ) jCast colJ
  let simBit (v : Rows FJ) (c : Fin (FC v)) : Bool :=
    (PaddedBatch.simulator A (rsrMaxAsk R Bq (nz v.1))).output
      (R.ask (List.ofFn (xz v.1))
        (fun k => raz v.1 ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩) v.2)
      (AdaptiveSATBlocks.readTable (tsz v.1) c)
      (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (chkaz v.1) (jCast v)) c)
  have hInner : Counts s3 (fun v => ∑ c : Fin (FC v), if simBit v c = true then 1 else 0) := by
    refine (hr2.row FJ).filter simBit ?_
    have colC := Counts.column s3 FC
    have hTc := Writes.subrow (m := fun v : Rows FC => FC v.1)
      ((hcA.row FJ).row FC) ((htsz.row FJ).row FC) (fun v => v.2) colC
    have hBits := Writes.subrow (m := fun v : Rows FC => FC v.1)
      ((hsA.row FJ).row FC) (hChkJ.row FC) (fun v => v.2) colC
    exact PaddedBatch.simulator_writer A ((hN.row FJ).row FC) (hQj.row FC) _ hTc _ hBits
  exact (hk2.row FJ).lt hInner

private theorem rsr_evalOut_writer (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (hR : R.Clocked)
    {Y : Type} {sy : Y → List Bool} {ny : Y → Nat}
    (xy : ∀ y, Transcript (ny y))
    (tapey : ∀ y, Transcript (rsrTapeLen R A Bq (ny y)))
    (ansy : ∀ y, Transcript (rsrTotSlots R A Bq (ny y)))
    (hc : Counts sy (fun y => R.coins (ny y))) (hq : Counts sy (fun y => R.slots (ny y)))
    (hN : Counts sy (fun y => rsrMaxAsk R Bq (ny y)))
    (hk2 : Counts sy (fun y => rsrK2 R (ny y))) (hr2 : Counts sy (fun y => rsrRep2 R (ny y)))
    (hsA : Counts sy (fun y => PaddedBatch.slots A (rsrMaxAsk R Bq (ny y))))
    (hcA : Counts sy (fun y => A.coins.eval (rsrMaxAsk R Bq (ny y))))
    (hxy : Writes sy (fun y => List.ofFn (xy y)))
    (htapey : Writes sy (fun y => List.ofFn (tapey y)))
    (hansy : Writes sy (fun y => List.ofFn (ansy y))) :
    Tests sy (fun y => rsrEvalOut R A Bq (ny y) (xy y) (tapey y) (ansy y)) := by
  let F96 (_ : Y) := 96
  obtain ⟨hRs, hTs⟩ := Writes.blocks (n := fun y => rsrRep2 R (ny y) * A.coins.eval (rsrMaxAsk R Bq (ny y)))
    ((Counts.constant sy 96).mul hc) htapey
  let s2 := rowInput sy F96
  have colA := Counts.column sy F96
  have hRa := Writes.subrow (m := fun _ : Rows F96 => 96) (hc.row F96) (hRs.row F96) (fun v => v.2) colA
  have hChkA := Writes.subrow (m := fun _ : Rows F96 => 96)
    ((hq.mul (hr2.mul hsA)).row F96) (hansy.row F96) (fun v => v.2) colA
  let replyFn (v : Rows F96) : Transcript (R.slots (List.ofFn (xy v.1)).length) :=
    fun j => decide (rsrK2 R (ny v.1) < ∑ c : Fin (rsrRep2 R (ny v.1)),
      if (PaddedBatch.simulator A (rsrMaxAsk R Bq (ny v.1))).output
        (R.ask (List.ofFn (xy v.1))
          (fun k => AdaptiveSATBlocks.readTable (readPair (tapey v.1)).1 v.2
            ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩) j)
        (AdaptiveSATBlocks.readTable (readPair (tapey v.1)).2 c)
        (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (ansy v.1) v.2)
          ⟨j.val, by simpa only [List.length_ofFn] using j.isLt⟩) c) then 1 else 0)
  have hReplies : Writes s2 (fun v => List.ofFn (replyFn v)) :=
    rsr_replies_writer R A Bq hR (fun v : Rows F96 => xy v.1)
      (fun v => AdaptiveSATBlocks.readTable (readPair (tapey v.1)).1 v.2)
      (fun v => (readPair (tapey v.1)).2)
      (fun v => AdaptiveSATBlocks.readTable (ansy v.1) v.2)
      (hq.row F96) (hN.row F96) (hk2.row F96) (hr2.row F96) (hsA.row F96) (hcA.row F96)
      (hxy.row F96) hRa (hTs.row F96) hChkA
  have hSeed : Writes s2 (fun v => frame (List.ofFn (xy v.1))
      (List.ofFn fun k : Fin (R.coins (List.ofFn (xy v.1)).length) =>
        AdaptiveSATBlocks.readTable (readPair (tapey v.1)).1 v.2
          ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)) :=
    (hxy.row F96).pair (hRa.eq fun v => List.ext_getElem (by simp only [List.length_ofFn]) fun i hi _ => by
      simp only [List.getElem_ofFn])
  let postArg (v : Rows F96) : R.Reply :=
    ⟨⟨List.ofFn (xy v.1), fun k => AdaptiveSATBlocks.readTable (readPair (tapey v.1)).1 v.2
      ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩⟩, replyFn v⟩
  have hReplyW : Writes s2 (fun v => R.replyWord (postArg v)) :=
    hSeed.pair hReplies
  have hPost : Tests s2 (fun v => R.post (postArg v).1.1 (postArg v).1.2 (postArg v).2) :=
    hR.2.2.2.pull postArg hReplyW
  have hOuter := (Counts.constant sy 96).filter (fun (y : Y) (a : Fin 96) =>
    R.post (postArg ⟨y, a⟩).1.1 (postArg ⟨y, a⟩).1.2 (postArg ⟨y, a⟩).2) hPost
  exact (Counts.constant sy 48).lt hOuter

private theorem rsr_adv_timed (R : NonAdaptiveRSRSpec) (A : PolynomialSATBatchDecision)
    (Bq : Polynomial Nat) (hR : R.Clocked)
    (hBq : ∀ z : Rows R.count, (R.ask z.1.1 z.1.2 z.2).length ≤ Bq.eval (rowInput R.seedWord R.count z).length)
    {X : Type} {s : X → List Bool} {n : X → Nat}
    (x : ∀ z, Transcript (n z)) (adv : ∀ z, Transcript (rsrAdvLen R A Bq (n z)))
    (guess : X → Bool) (proof : ∀ z, Transcript (rsrProofLen R A Bq (n z)))
    (hn : Counts s n) (hx : Writes s (fun z => List.ofFn (x z)))
    (hadv : Writes s (fun z => List.ofFn (adv z))) (hg : Tests s guess)
    (hproof : Writes s (fun z => List.ofFn (proof z))) :
    Tests s (fun z => rsrAdvTest R A Bq (n z) (x z) (adv z) (guess z) (proof z)) := by
  have hc := rsr_counts_of_len hR.1 hn
  have hq := rsr_counts_of_len hR.2.1 hn
  have hN : Counts s (fun z => rsrMaxAsk R Bq (n z)) :=
    (hq.add ((((Counts.constant s 2).mul hn).add (Counts.constant s 1)).add hc)).eval Bq
  have hk2 : Counts s (fun z => rsrK2 R (n z)) :=
    (Counts.constant s 6).mul ((Counts.constant s 8).add ((Counts.constant s 96).mul hq))
  have hr2 : Counts s (fun z => rsrRep2 R (n z)) := (Counts.constant s 2).mul hk2
  have hsA : Counts s (fun z => PaddedBatch.slots A (rsrMaxAsk R Bq (n z))) :=
    (hN.eval A.time).add (Counts.constant s 1)
  have hcA : Counts s (fun z => A.coins.eval (rsrMaxAsk R Bq (n z))) := hN.eval A.coins
  have hwA : Counts s (fun z => PaddedBatch.width A (rsrMaxAsk R Bq (n z))) :=
    ((((Counts.constant s 2).mul hN).add (Counts.constant s 1)).add hcA).add
      ((hN.eval A.time).mul (Counts.constant s (BitOracleReplace.pushBound A.machine)))
  have hQ : Counts s (fun z => rsrTotSlots R A Bq (n z)) :=
    (Counts.constant s 96).mul (hq.mul (hr2.mul hsA))
  have hTL : Counts s (fun z => rsrTapeLen R A Bq (n z)) :=
    ((Counts.constant s 96).mul hc).add (hr2.mul hcA)
  let tF (z : X) := rsrNumTapes R A Bq (n z)
  let tQF (z : X) := tF z * rsrTotSlots R A Bq (n z)
  have ht : Counts s tF :=
    ((Counts.constant s 4800).mul (hn.add (Counts.constant s 1))).mul ((hQ.mul hQ).same fun _ => (sq _).symm)
  have htQ : Counts s tQF := ht.mul hQ
  have hWrow : Counts s (fun z => 96 * (R.slots (n z) * (rsrRep2 R (n z) *
      (PaddedBatch.slots A (rsrMaxAsk R Bq (n z)) * PaddedBatch.width A (rsrMaxAsk R Bq (n z)))))) :=
    (Counts.constant s 96).mul (hq.mul (hr2.mul (hsA.mul hwA)))
  obtain ⟨hThBits, hTapes⟩ := Writes.blocks (n := fun z => tF z * rsrTapeLen R A Bq (n z)) htQ hadv
  obtain ⟨hChkAll, hWitAll⟩ := Writes.blocks (n := fun z => tF z * (96 * (R.slots (n z) *
      (rsrRep2 R (n z) * (PaddedBatch.slots A (rsrMaxAsk R Bq (n z)) *
        PaddedBatch.width A (rsrMaxAsk R Bq (n z))))))) htQ hproof
  have hThresh : Counts s (fun z => ∑ idx : Fin (tQF z),
      if (readPair (adv z)).1 idx then 1 else 0) :=
    htQ.filter _ (Tests.digit (hThBits.row tQF) (fun v => v.2) (Counts.column s tQF))
  have hYes : Counts s (fun z => ∑ idx : Fin (tQF z),
      if (readPair (proof z)).1 idx then 1 else 0) :=
    htQ.filter _ (Tests.digit (hChkAll.row tQF) (fun v => v.2) (Counts.column s tQF))
  have hAllTruth := rsr_adv_allTruth R A Bq hR hBq x adv proof hc hq hN hr2 hsA hcA hwA hQ hTL ht hWrow
    hx hTapes hChkAll hWitAll
  have hCorr : Counts s (fun z => ∑ i : Fin (tF z),
      if rsrEvalOut R A Bq (n z) (x z) (AdaptiveSATBlocks.readTable (readPair (adv z)).2 i)
          (AdaptiveSATBlocks.readTable (readPair (proof z)).1 i) == guess z then 1 else 0) := by
    refine ht.filter _ ?_
    have colI := Counts.column s tF
    have hTapeI := Writes.subrow (m := fun v : Rows tF => tF v.1) (hTL.row tF) (hTapes.row tF) (fun v => v.2) colI
    have hChkI := Writes.subrow (m := fun v : Rows tF => tF v.1) (hQ.row tF) (hChkAll.row tF) (fun v => v.2) colI
    have hOutBit := rsr_evalOut_writer R A Bq hR (fun v : Rows tF => x v.1)
      (fun v => AdaptiveSATBlocks.readTable (readPair (adv v.1)).2 v.2)
      (fun v => AdaptiveSATBlocks.readTable (readPair (proof v.1)).1 v.2)
      (hc.row tF) (hq.row tF) (hN.row tF) (hk2.row tF) (hr2.row tF) (hsA.row tF) (hcA.row tF)
      (hx.row tF) hTapeI hChkI
    exact hOutBit.beq (hg.row tF)
  exact (hAllTruth.and (hThresh.le hYes)).and (ht.lt ((Counts.constant s 2).mul hCorr))

/-- **Feigenbaum–Fortnow advice extraction (§B.11.2)**:
if `L` admits a uniform non-adaptive randomized self-reduction with strictly
length-dependent per-slot query marginals and `L ∈ BPP^NP_∥`, then
`L ∈ NP/poly ∩ coNP/poly` (`TwoSidedAdvice L`). -/
theorem rsr_batch_two_sided_advice {L : List Bool → Prop}
    (hRSR : NonAdaptiveRSR L) (hBatch : InBPPNPBatch L) : TwoSidedAdvice L := by
  classical
  obtain ⟨R, hRclock, hRerr, hRmarg⟩ := hRSR
  obtain ⟨A, hAerr⟩ := batch_np_iff_sat.mp hBatch
  obtain ⟨Bq, hBq⟩ := hRclock.2.2.1.length.bound
  refine advice_of_tests (rsrAdvTest R A Bq)
    (fun hn => rsr_adv_sizes R A Bq hRclock.1 hRclock.2.1 hn)
    (fun x adv g pr hn hx hadv hg hpr => rsr_adv_timed R A Bq hRclock hBq x adv g pr hn hx hadv hg hpr)
    fun n => ?_
  let N := rsrMaxAsk R Bq n
  let qR := R.slots n
  have hqR_pos : 0 < qR := R.slots_pos n
  let k2 := rsrK2 R n
  let rep2 := rsrRep2 R n
  have hrep2_pos : 0 < rep2 := by dsimp [rep2, rsrRep2, rsrK2]; omega
  let sA := PaddedBatch.slots A N
  have hsA_pos : 0 < sA := by dsimp [sA, PaddedBatch.slots]; omega
  let wA := PaddedBatch.width A N
  let Q := rsrTotSlots R A Bq n
  have hQ_pos : 0 < Q := Nat.mul_pos (by decide) (Nat.mul_pos hqR_pos (Nat.mul_pos hrep2_pos hsA_pos))
  let TL := rsrTapeLen R A Bq n
  let t := rsrNumTapes R A Bq n
  let label (x : Transcript n) : Bool := characteristic L (List.ofFn x)
  let queryAt (x : Transcript n) (tape : Transcript TL) (idx : Fin Q) : List Bool :=
    let w := List.ofFn x
    let sp := readPair (m := 96 * R.coins n) (n := rep2 * A.coins.eval N) tape
    let ⟨a, j0, c, u⟩ := (slotEquiv 96 qR rep2 sA).symm idx
    let ra0 := AdaptiveSATBlocks.readTable sp.1 a
    let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
    let j : Fin (R.slots w.length) := ⟨j0.val, by simpa only [w, List.length_ofFn] using j0.isLt⟩
    PaddedBatch.query A N (R.ask w ra j) (AdaptiveSATBlocks.readTable sp.2 c) u
  let answer (x : Transcript n) (tape : Transcript TL) (idx : Fin Q) : Bool :=
    answerBit (queryAt x tape idx)
  let out (x : Transcript n) (tape : Transcript TL) (ans : Transcript Q) : Bool :=
    rsrEvalOut R A Bq n x tape ans
  -- 1. Each SAT query slot has strictly input-independent marginal over `Transcript n`.
  have hmarg : ∀ (x y : Transcript n) (idx : Fin Q),
      eventCount (Transcript TL) (fun tape => answer x tape idx = true) =
        eventCount (Transcript TL) (fun tape => answer y tape idx = true) := by
    intro x y idx
    let eP : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) ≃ Transcript TL :=
      pairEquiv (96 * R.coins n) (rep2 * A.coins.eval N)
    rcases hidx_eq : (slotEquiv 96 qR rep2 sA).symm idx with ⟨a, j0, c, u⟩
    have hcalc (z : Transcript n) :
        eventCount (Transcript TL) (fun tape => answer z tape (slotEquiv 96 qR rep2 sA (a, j0, c, u)) = true) *
          Fintype.card (Transcript (R.coins n)) =
        (∑ q ∈ wordsLe N,
          eventCount (Transcript (R.coins (List.ofFn z).length))
            (fun r => R.ask (List.ofFn z) r ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q) *
          eventCount (Transcript (rep2 * A.coins.eval N))
            (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true)) *
          Fintype.card (Fin 96 → Transcript (R.coins n)) := by
      rw [← eventCount_equiv eP]
      let askOf (rs : Transcript (96 * R.coins n)) : List Bool :=
        R.ask (List.ofFn z)
          (fun k => AdaptiveSATBlocks.readTable rs a ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
          ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩
      have hreP (rs : Transcript (96 * R.coins n)) (ts : Transcript (rep2 * A.coins.eval N)) :
          readPair (m := 96 * R.coins n) (n := rep2 * A.coins.eval N) (eP (rs, ts)) = (rs, ts) :=
        readPair_pairEquiv rs ts
      have heq : (fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) =>
            answer z (eP p) (slotEquiv 96 qR rep2 sA (a, j0, c, u)) = true) =
          fun p => answerBit (PaddedBatch.query A N (askOf p.1) (AdaptiveSATBlocks.readTable p.2 c) u) = true :=
        funext fun ⟨rs, ts⟩ => propext (by simp only [answer, queryAt, hreP, Equiv.symm_apply_apply, askOf])
      rw [heq, eventCount_partition_words (N := N) (fun p => askOf p.1)
        (fun p => (rsr_ask_length_le R hBq _ _ _).trans (by simp [N, rsrMaxAsk]))]
      have hterm (q : List Bool) :
          eventCount _ (fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) =>
            askOf p.1 = q ∧ answerBit (PaddedBatch.query A N (askOf p.1) (AdaptiveSATBlocks.readTable p.2 c) u) = true) =
          eventCount (Transcript (96 * R.coins n)) (fun rs => askOf rs = q) *
            eventCount (Transcript (rep2 * A.coins.eval N))
              (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true) := by
        rw [← eventCount_prod_and]
        congr 1; funext p; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩⟩
      simp only [hterm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcoord : eventCount (Transcript (96 * R.coins n)) (fun rs => askOf rs = q) *
          Fintype.card (Transcript (R.coins n)) =
          eventCount (Transcript (R.coins (List.ofFn z).length))
            (fun r => R.ask (List.ofFn z) r ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q) *
          Fintype.card (Fin 96 → Transcript (R.coins n)) := by
        rw [← eventCount_equiv (tableEquiv 96 (R.coins n))]
        have hs : (fun rs : Fin 96 → Transcript (R.coins n) => askOf (tableEquiv 96 (R.coins n) rs) = q) =
            fun rs => R.ask (List.ofFn z) (fun k => rs a ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q := funext fun rs => by simp [askOf, readTable_tableEquiv]
        rw [hs, eventCount_coord a (P := fun r : Transcript (R.coins n) =>
          R.ask (List.ofFn z) (fun k => r ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
            ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q)]
        congr 1
        let eCast : Transcript (R.coins n) ≃ Transcript (R.coins (List.ofFn z).length) :=
          Equiv.piCongrLeft' _ (finCongr (by simp))
        rw [← eventCount_equiv eCast]
        congr 1
      calc _ = (eventCount (Transcript (96 * R.coins n)) (fun rs => askOf rs = q) *
            Fintype.card (Transcript (R.coins n))) *
            eventCount (Transcript (rep2 * A.coins.eval N))
              (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true) := by ring
        _ = (eventCount (Transcript (R.coins (List.ofFn z).length))
              (fun r => R.ask (List.ofFn z) r ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q) *
            eventCount (Transcript (rep2 * A.coins.eval N))
              (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true)) *
            Fintype.card (Fin 96 → Transcript (R.coins n)) := by rw [hcoord]; ring
    have hidx : slotEquiv 96 qR rep2 sA (a, j0, c, u) = idx := by
      rw [← hidx_eq]; exact Equiv.apply_symm_apply (slotEquiv 96 qR rep2 sA) idx
    have hx := hcalc x
    have hy := hcalc y
    rw [hidx] at hx hy
    have hsum_eq : (∑ q ∈ wordsLe N,
          eventCount (Transcript (R.coins (List.ofFn x).length))
            (fun r => R.ask (List.ofFn x) r ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q) *
          eventCount (Transcript (rep2 * A.coins.eval N))
            (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true)) =
        ∑ q ∈ wordsLe N,
          eventCount (Transcript (R.coins (List.ofFn y).length))
            (fun r => R.ask (List.ofFn y) r ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ = q) *
          eventCount (Transcript (rep2 * A.coins.eval N))
            (fun ts => answerBit (PaddedBatch.query A N q (AdaptiveSATBlocks.readTable ts c) u) = true) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hlen : (List.ofFn x).length = (List.ofFn y).length := by simp
      have hm := hRmarg (List.ofFn x) (List.ofFn y) hlen ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩ q
      have hcast : ∀ {a b : Nat} (h : a = b) (i : Fin (R.slots a)) (hi : i.val < R.slots b),
          h ▸ i = ⟨i.val, hi⟩ := by rintro _ _ rfl i _; rfl
      rwa [hcast hlen] at hm
    rw [hsum_eq, ← hy] at hx
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hx
  -- 2. Amplified simulation succeeds with probability ≥ 99/100 (error ≤ 1/128).
  have hcorrect : ∀ x : Transcript n,
      (99 / 100 : ℝ) ≤ FiniteConcentration.uniformMean (boundedScore label answer out x) := by
    intro x
    let w := List.ofFn x
    let eP : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) ≃ Transcript TL :=
      pairEquiv (96 * R.coins n) (rep2 * A.coins.eval N)
    let badOut (rs : Transcript (96 * R.coins n)) : Prop :=
      decide (48 < ∑ a : Fin 96,
        let ra0 := AdaptiveSATBlocks.readTable rs a
        let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
        if R.post w ra (fun j => characteristic L (R.ask w ra j)) then 1 else 0) ≠ label x
    let badIn (rs : Transcript (96 * R.coins n)) (ts : Transcript (rep2 * A.coins.eval N)) : Prop :=
      ∃ p : Fin 96 × Fin qR,
        let ra0 := AdaptiveSATBlocks.readTable rs p.1
        let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
        let qj := R.ask w ra ⟨p.2.val, by simpa only [w, List.length_ofFn] using p.2.isLt⟩
        decide (k2 < ∑ c : Fin rep2,
          let tc := AdaptiveSATBlocks.readTable ts c
          if (PaddedBatch.simulator A N).output qj tc
            (fun u => answerBit (PaddedBatch.query A N qj tc u)) then 1 else 0) ≠
          characteristic L qj
    have hbad_out : 256 * eventCount (Transcript (96 * R.coins n)) badOut ≤
        Fintype.card (Transcript (96 * R.coins n)) := by
      let g (ra0 : Transcript (R.coins n)) : Bool :=
        let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
        R.post w ra (fun j => characteristic L (R.ask w ra j))
      have hg : 3 * eventCount (Transcript (R.coins n)) (fun r => g r ≠ label x) ≤
          Fintype.card (Transcript (R.coins n)) := by
        let eCast : Transcript (R.coins n) ≃ Transcript (R.coins w.length) :=
          Equiv.piCongrLeft' _ (finCongr (by simp [w]))
        have hr := hRerr w
        rw [← eventCount_equiv eCast, ← Fintype.card_congr eCast] at hr
        exact hr
      exact majority_error_iff g (label x) 8 (k := 48) rfl hg
    have hbad_in (rs : Transcript (96 * R.coins n)) :
        256 * eventCount (Transcript (rep2 * A.coins.eval N)) (badIn rs) ≤
          Fintype.card (Transcript (rep2 * A.coins.eval N)) := by
      have hunion := eventCount_union_fin (fun p : Fin 96 × Fin qR =>
        fun ts : Transcript (rep2 * A.coins.eval N) =>
          let ra0 := AdaptiveSATBlocks.readTable rs p.1
          let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
          let qj := R.ask w ra ⟨p.2.val, by simpa only [w, List.length_ofFn] using p.2.isLt⟩
          decide (k2 < ∑ c : Fin rep2,
            let tc := AdaptiveSATBlocks.readTable ts c
            if (PaddedBatch.simulator A N).output qj tc
              (fun u => answerBit (PaddedBatch.query A N qj tc u)) then 1 else 0) ≠
            characteristic L qj)
      let S := 8 + 96 * qR
      have hpowS : 256 * (96 * qR) ≤ 2 ^ S := by
        rw [show S = 8 + 96 * qR from rfl, pow_add, show (2 : Nat) ^ 8 = 256 by decide]
        exact Nat.mul_le_mul_left 256 (Nat.lt_two_pow_self.le)
      have heach (p : Fin 96 × Fin qR) :
          2 ^ S * eventCount (Transcript (rep2 * A.coins.eval N)) (fun ts =>
            let ra0 := AdaptiveSATBlocks.readTable rs p.1
            let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
            let qj := R.ask w ra ⟨p.2.val, by simpa only [w, List.length_ofFn] using p.2.isLt⟩
            decide (k2 < ∑ c : Fin rep2,
              let tc := AdaptiveSATBlocks.readTable ts c
              if (PaddedBatch.simulator A N).output qj tc
                (fun u => answerBit (PaddedBatch.query A N qj tc u)) then 1 else 0) ≠
              characteristic L qj) ≤ Fintype.card (Transcript (rep2 * A.coins.eval N)) := by
        let ra0 := AdaptiveSATBlocks.readTable rs p.1
        let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
        let qj := R.ask w ra ⟨p.2.val, by simpa only [w, List.length_ofFn] using p.2.isLt⟩
        exact majority_error_iff
          (fun tc => (PaddedBatch.simulator A N).output qj tc
            (fun u => answerBit (PaddedBatch.query A N qj tc u)))
          (characteristic L qj) S rfl
          (PaddedBatch.error A N 3 hAerr qj ((rsr_ask_length_le R hBq _ _ _).trans (by simp [N, rsrMaxAsk, w])))
      have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => heach p
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hsum
      have htot := (Nat.mul_le_mul_left (2 ^ S) hunion).trans hsum
      have hle := (Nat.mul_le_mul_right _ hpowS).trans htot
      rw [Nat.mul_right_comm 256, Nat.mul_comm _ (96 * qR)] at hle
      exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos (by decide : 0 < 96) hqR_pos)
    have herr_tot : 128 * eventCount (Transcript TL) (fun tape => out x tape (answer x tape) ≠ label x) ≤
        Fintype.card (Transcript TL) := by
      rw [← eventCount_equiv eP, ← Fintype.card_congr eP]
      have hsub : eventCount _ (fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) =>
            out x (eP p) (answer x (eP p)) ≠ label x) ≤
          eventCount (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N))
            (fun p => badOut p.1 ∨ badIn p.1 p.2) := by
        refine eventCount_mono fun ⟨rs, ts⟩ hne => ?_
        by_contra hok
        dsimp only [badOut, badIn] at hok
        push Not at hok
        apply hne
        have hin : ∀ p : Fin 96 × Fin qR,
            let ra0 := AdaptiveSATBlocks.readTable rs p.1
            let ra : Transcript (R.coins w.length) := fun k => ra0 ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
            let qj := R.ask w ra ⟨p.2.val, by simpa only [w, List.length_ofFn] using p.2.isLt⟩
            decide (k2 < ∑ c : Fin rep2,
              let tc := AdaptiveSATBlocks.readTable ts c
              if (PaddedBatch.simulator A N).output qj tc
                (fun u => answerBit (PaddedBatch.query A N qj tc u)) then 1 else 0) =
              characteristic L qj := hok.2
        have hreps (a : Fin 96) :
            (fun j : Fin (R.slots w.length) =>
              decide (k2 < ∑ c : Fin rep2,
                if (PaddedBatch.simulator A N).output
                  (R.ask w (fun k => AdaptiveSATBlocks.readTable rs a ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩) j)
                  (AdaptiveSATBlocks.readTable ts c)
                  (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
                    (AdaptiveSATBlocks.readTable (answer x (eP (rs, ts))) a)
                    ⟨j.val, by simpa only [w, List.length_ofFn] using j.isLt⟩) c) then 1 else 0)) =
            fun j => characteristic L (R.ask w
              (fun k => AdaptiveSATBlocks.readTable rs a ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩) j) := by
          funext j
          have hreP : readPair (m := 96 * R.coins n) (n := rep2 * A.coins.eval N) (eP (rs, ts)) = (rs, ts) :=
            readPair_pairEquiv rs ts
          have := hin (a, ⟨j.val, by simpa only [w, List.length_ofFn] using j.isLt⟩)
          have hbits (c : Fin rep2) :
              AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
                (AdaptiveSATBlocks.readTable (answer x (eP (rs, ts))) a)
                ⟨j.val, by simpa only [w, List.length_ofFn] using j.isLt⟩) c =
              fun u => answerBit (PaddedBatch.query A N
                (R.ask w (fun k => AdaptiveSATBlocks.readTable rs a ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩) j)
                (AdaptiveSATBlocks.readTable ts c) u) := by
            funext u
            rw [readTable3_eq (a := 96) (b := qR) (c := rep2) (d := sA) (answer x (eP (rs, ts)))
              a ⟨j.val, by simpa only [w, List.length_ofFn] using j.isLt⟩ c u]
            simp only [answer, queryAt, hreP, Equiv.symm_apply_apply]
            rfl
          refine (congrArg (fun m => decide (k2 < m)) (Finset.sum_congr rfl fun c _ =>
            congrArg (fun b : Bool => if b = true then 1 else 0)
              (congrArg ((PaddedBatch.simulator A N).output _ _) (hbits c)))).trans this
        have hout_eq : out x (eP (rs, ts)) (answer x (eP (rs, ts))) =
            decide (48 < ∑ a : Fin 96,
              let ra : Transcript (R.coins w.length) :=
                fun k => AdaptiveSATBlocks.readTable rs a ⟨k.val, by simpa only [w, List.length_ofFn] using k.isLt⟩
              if R.post w ra (fun j => characteristic L (R.ask w ra j)) then 1 else 0) := by
          have hreP' : readPair (m := 96 * R.coins n) (n := rsrRep2 R n * A.coins.eval (rsrMaxAsk R Bq n))
              (eP (rs, ts)) = (rs, ts) := readPair_pairEquiv rs ts
          simp only [out, rsrEvalOut, hreP']
          exact congrArg (fun m => decide (48 < m)) (Finset.sum_congr rfl fun a _ =>
            congrArg (fun b : Bool => if b = true then 1 else 0)
              (congrArg (R.post w _) (hreps a)))
        rw [hout_eq]; exact hok.1
      have hor : eventCount (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N))
            (fun p => badOut p.1 ∨ badIn p.1 p.2) ≤
          eventCount (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N)) (fun p => badOut p.1) +
          eventCount (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N)) (fun p => badIn p.1 p.2) := by
        have h := (eventCount_union_fin
          (fun (b : Bool) (p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N)) =>
            if b then badIn p.1 p.2 else badOut p.1)).trans_eq (by
          rw [Fintype.sum_bool, Nat.add_comm])
        exact (eventCount_mono fun p hp => by rcases hp with h1 | h2; exact ⟨false, h1⟩; exact ⟨true, h2⟩).trans h
      have h1 : 256 * eventCount _ (fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) =>
            badOut p.1) ≤ Fintype.card (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N)) := by
        rw [eventCount_fst, Fintype.card_prod, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hbad_out
      have h2 : 256 * eventCount _ (fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) =>
            badIn p.1 p.2) ≤ Fintype.card (Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N)) := by
        rw [eventCount_pair (P := fun p : Transcript (96 * R.coins n) × Transcript (rep2 * A.coins.eval N) => badIn p.1 p.2), Finset.mul_sum]
        refine (Finset.sum_le_sum fun rs _ => hbad_in rs).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]
      have h256 := Nat.mul_le_mul_left 256 (hsub.trans hor)
      rw [Nat.mul_add] at h256
      omega
    have hcompl := eventCount_compl (fun tape : Transcript TL => out x tape (answer x tape) ≠ label x)
    have hgood : eventCount (Transcript TL) (fun tape => out x tape (answer x tape) = label x) =
        eventCount (Transcript TL) (fun tape => ¬ out x tape (answer x tape) ≠ label x) :=
      congrArg (eventCount _) (funext fun _ => propext not_not.symm)
    have hc : (0 : ℝ) < Fintype.card (Transcript TL) := Nat.cast_pos.mpr Fintype.card_pos
    unfold FiniteConcentration.uniformMean uniformPrior
    rw [← Finset.mul_sum, inv_mul_eq_div, le_div_iff₀ hc]
    have hsum : ∑ tape : Transcript TL, boundedScore label answer out x tape =
        (eventCount (Transcript TL) (fun tape => out x tape (answer x tape) = label x) : ℝ) := by
      simp only [boundedScore, eventCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    rw [hsum]
    have hnat : 99 * Fintype.card (Transcript TL) ≤
        100 * eventCount (Transcript TL) (fun tape => out x tape (answer x tape) = label x) := by omega
    have hreal : (99 : ℝ) * Fintype.card (Transcript TL) ≤
        100 * (eventCount (Transcript TL) (fun tape => out x tape (answer x tape) = label x) : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- 3. Apply Feigenbaum–Fortnow fixed-advice theorem and serialize advice/proofs.
  obtain ⟨tapes, thresh, hcert⟩ := fixed_advice_certifies_both n Q hQ_pos
    (by simp [Transcript]) label answer out hmarg hcorrect
  have hthresh_le : thresh ≤ t * Q := by
    let x0 : Transcript n := fun _ => false
    obtain ⟨chk, _, hge, _⟩ := (hcert x0 (label x0)).mpr rfl
    exact hge.trans ((eventCount_le_card _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; rfl))
  let thBits : Transcript (t * Q) := fun idx => decide (idx.val < thresh)
  let adv : Transcript (rsrAdvLen R A Bq n) :=
    pairEquiv (t * Q) (t * TL) (thBits, tableEquiv t TL tapes)
  have hAdvSp : readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
      (n := rsrNumTapes R A Bq n * rsrTapeLen R A Bq n) adv = (thBits, tableEquiv t TL tapes) :=
    readPair_pairEquiv thBits (tableEquiv t TL tapes)
  have hAdv1 : (readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
      (n := rsrNumTapes R A Bq n * rsrTapeLen R A Bq n) adv).1 = thBits := congrArg Prod.fst hAdvSp
  have hAdv2 : (readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
      (n := rsrNumTapes R A Bq n * rsrTapeLen R A Bq n) adv).2 = tableEquiv t TL tapes := congrArg Prod.snd hAdvSp
  have hTapeI (i : Fin t) : AdaptiveSATBlocks.readTable (m := rsrNumTapes R A Bq n)
      (n := rsrTapeLen R A Bq n) (tableEquiv t TL tapes) i = tapes i :=
    readTable_tableEquiv tapes i
  refine ⟨adv, fun x guess => ?_⟩
  rw [← hcert x guess]
  have hth_eq : (∑ idx : Fin (t * Q), if (readPair adv).1 idx then 1 else 0) = thresh := by
    rw [hAdv1]
    exact unary_weight_le hthresh_le
  constructor
  · rintro ⟨pr, hpr⟩
    let pSp := readPair (m := t * Q) (n := t * (96 * (qR * (rep2 * (sA * wA))))) pr
    let checked (i : Fin t) (idx : Fin Q) : Bool := AdaptiveSATBlocks.readTable pSp.1 i idx
    refine ⟨checked, ?_, ?_, ?_⟩
    · intro i idx hbit
      simp only [rsrAdvTest, Bool.and_eq_true] at hpr
      have htr := hpr.1.1
      simp only [List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff,
        Bool.or_eq_true, Bool.not_eq_true'] at htr
      rcases hidx_eq : (slotEquiv 96 qR rep2 sA).symm idx with ⟨a, j0, c, u⟩
      have hidx : slotEquiv 96 qR rep2 sA (a, j0, c, u) = idx := by
        rw [← hidx_eq]; exact Equiv.apply_symm_apply (slotEquiv 96 qR rep2 sA) idx
      have hrow := htr i a j0 c u
      rcases hrow with hff | hsat
      · have hcf : checked i idx = false :=
          ((readTable3_eq (checked i) a j0 c u).trans (congrArg (checked i) hidx)).symm.trans hff
        rw [hbit] at hcf; cases hcf
      · simp only [hAdv2] at hsat
        have hti : AdaptiveSATBlocks.readTable (m := rsrNumTapes R A Bq n)
            (n := rsrTapeLen R A Bq n) (tableEquiv t TL tapes) i = tapes i :=
          readTable_tableEquiv tapes i
        have hqeq : PaddedBatch.query A N
            (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable (readPair (tapes i)).1 a
              ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
            (AdaptiveSATBlocks.readTable (readPair (tapes i)).2 c) u =
            queryAt x (tapes i) idx := by
          simp only [queryAt, hidx_eq]
        have hqb := PaddedBatch.query_bound A N
          (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable (readPair (tapes i)).1 a
            ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
            ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
          ((rsr_ask_length_le R hBq _ _ _).trans (by simp [N, rsrMaxAsk]))
          (AdaptiveSATBlocks.readTable (readPair (tapes i)).2 c) u
        rw [hqeq] at hqb
        have hq_full : PaddedBatch.query A N
            (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable
              (readPair (AdaptiveSATBlocks.readTable (tableEquiv t TL tapes) i)).1 a
              ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
            (AdaptiveSATBlocks.readTable
              (readPair (AdaptiveSATBlocks.readTable (tableEquiv t TL tapes) i)).2 c) u =
            queryAt x (tapes i) idx :=
          (congrArg (fun tp : Transcript TL => PaddedBatch.query A N
            (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable (readPair tp).1 a
              ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
            (AdaptiveSATBlocks.readTable (readPair tp).2 c) u) hti).trans hqeq
        have hsat' : (paddedCircuit wA (queryAt x (tapes i) idx)).eval
            (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
              (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
                (AdaptiveSATBlocks.readTable pSp.2 i) a) j0) c) u) = true :=
          (congrArg (fun q => (paddedCircuit wA q).eval _) hq_full.symm).trans hsat
        have hcb : circuitSATBit (paddedCircuit wA (queryAt x (tapes i) idx)) = true :=
          (circuit_sat_bit_true _).mpr ⟨_, hsat'⟩
        rw [padded_circuit_sat_bit wA _ hqb] at hcb
        exact hcb
    · simp only [rsrAdvTest, Bool.and_eq_true, decide_eq_true_eq] at hpr
      have hge' : thresh ≤ ∑ idx : Fin (t * Q), if pSp.1 idx = true then 1 else 0 := by
        rw [← hth_eq]; exact hpr.1.2
      refine hge'.trans_eq ?_
      rw [← Finset.card_filter]
      have hdec : (Finset.univ.filter fun idx : Fin (t * Q) => pSp.1 idx = true).card =
          eventCount (Fin (t * Q)) (fun idx => pSp.1 idx = true) := by
        unfold eventCount; congr 1; ext; simp
      rw [hdec, ← eventCount_equiv finProdFinEquiv]
      rfl
    · simp only [rsrAdvTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpr
      have hcorr_eq : (∑ i : Fin t,
          if rsrEvalOut R A Bq n x (AdaptiveSATBlocks.readTable (readPair adv).2 i)
              (AdaptiveSATBlocks.readTable (readPair pr).1 i) = guess then 1 else 0) =
          correctCount (fun i => out x (tapes i)) checked guess := by
        simp only [correctCount, eventCount, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hAdv2, hTapeI]
      rw [← hcorr_eq]
      exact hpr.2
  · rintro ⟨checked, htr, hge, hmaj⟩
    let chkFlat : Transcript (t * Q) := tableEquiv t Q checked
    have hwit_ex (i : Fin t) (a : Fin 96) (j0 : Fin qR) (c : Fin rep2) (u : Fin sA) :
        ∃ asgn : Transcript wA,
          checked i (slotEquiv 96 qR rep2 sA (a, j0, c, u)) = true →
          (paddedCircuit wA (queryAt x (tapes i) (slotEquiv 96 qR rep2 sA (a, j0, c, u)))).eval asgn = true := by
      by_cases hch : checked i (slotEquiv 96 qR rep2 sA (a, j0, c, u)) = true
      · have htrue : answerBit (queryAt x (tapes i) (slotEquiv 96 qR rep2 sA (a, j0, c, u))) = true := htr i _ hch
        have hqb : (queryAt x (tapes i) (slotEquiv 96 qR rep2 sA (a, j0, c, u))).length ≤ wA := by
          simp only [queryAt, Equiv.symm_apply_apply]
          exact PaddedBatch.query_bound A N _
            ((rsr_ask_length_le R hBq _ _ _).trans (by simp [N, rsrMaxAsk])) _ _
        rw [← padded_circuit_sat_bit wA _ hqb] at htrue
        obtain ⟨asgn, hasgn⟩ := (circuit_sat_bit_true _).mp htrue
        exact ⟨asgn, fun _ => hasgn⟩
      · exact ⟨fun _ => false, fun hc => (hch hc).elim⟩
    choose witOf hwitOf using hwit_ex
    let witFlat : Transcript (t * (96 * (qR * (rep2 * (sA * wA))))) :=
      tableEquiv t _ fun i => tableEquiv 96 _ fun a => tableEquiv qR _ fun j0 =>
        tableEquiv rep2 _ fun c => tableEquiv sA wA fun u => witOf i a j0 c u
    let pr : Transcript (rsrProofLen R A Bq n) := pairEquiv _ _ (chkFlat, witFlat)
    have hPrSp : readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
        (n := rsrNumTapes R A Bq n * (96 * (R.slots n * (rsrRep2 R n *
          (PaddedBatch.slots A (rsrMaxAsk R Bq n) * PaddedBatch.width A (rsrMaxAsk R Bq n)))))) pr =
        (chkFlat, witFlat) := readPair_pairEquiv chkFlat witFlat
    have hPr1 : (readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
        (n := rsrNumTapes R A Bq n * (96 * (R.slots n * (rsrRep2 R n *
          (PaddedBatch.slots A (rsrMaxAsk R Bq n) * PaddedBatch.width A (rsrMaxAsk R Bq n)))))) pr).1 =
        chkFlat := congrArg Prod.fst hPrSp
    have hPr2 : (readPair (m := rsrNumTapes R A Bq n * rsrTotSlots R A Bq n)
        (n := rsrNumTapes R A Bq n * (96 * (R.slots n * (rsrRep2 R n *
          (PaddedBatch.slots A (rsrMaxAsk R Bq n) * PaddedBatch.width A (rsrMaxAsk R Bq n)))))) pr).2 =
        witFlat := congrArg Prod.snd hPrSp
    have hChkI (i : Fin t) : AdaptiveSATBlocks.readTable (m := rsrNumTapes R A Bq n)
        (n := rsrTotSlots R A Bq n) chkFlat i = checked i := readTable_tableEquiv checked i
    refine ⟨pr, ?_⟩
    simp only [rsrAdvTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hAdv1, hAdv2, hPr1, hPr2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff,
        Bool.or_eq_true, Bool.not_eq_true']
      intro i a j0 c u
      by_cases hch : checked i (slotEquiv 96 qR rep2 sA (a, j0, c, u)) = true
      · right
        have hq : (paddedCircuit wA (PaddedBatch.query A N
            (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable (readPair (tapes i)).1 a
              ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
            (AdaptiveSATBlocks.readTable (readPair (tapes i)).2 c) u)).eval (witOf i a j0 c u) = true := by
          simpa only [queryAt, Equiv.symm_apply_apply] using hwitOf i a j0 c u hch
        have hwit_val : AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
              (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
                (AdaptiveSATBlocks.readTable witFlat i) a) j0) c) u = witOf i a j0 c u :=
          (congrArg (fun f : Transcript (96 * (qR * (rep2 * (sA * wA)))) =>
            AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
              (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable f a) j0) c) u)
            (readTable_tableEquiv _ i)).trans <|
          (congrArg (fun f : Transcript (qR * (rep2 * (sA * wA))) =>
            AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable
              (AdaptiveSATBlocks.readTable f j0) c) u)
            (readTable_tableEquiv _ a)).trans <|
          (congrArg (fun f : Transcript (rep2 * (sA * wA)) =>
            AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable f c) u)
            (readTable_tableEquiv _ j0)).trans <|
          (congrArg (fun f : Transcript (sA * wA) =>
            AdaptiveSATBlocks.readTable f u)
            (readTable_tableEquiv _ c)).trans <|
          readTable_tableEquiv _ u
        exact (congrArg₂ (fun (tp : Transcript TL) (wit : Transcript wA) =>
          (paddedCircuit wA (PaddedBatch.query A N
            (R.ask (List.ofFn x) (fun k => AdaptiveSATBlocks.readTable (readPair tp).1 a
              ⟨k.val, by simpa only [List.length_ofFn] using k.isLt⟩)
              ⟨j0.val, by simpa only [List.length_ofFn] using j0.isLt⟩)
            (AdaptiveSATBlocks.readTable (readPair tp).2 c) u)).eval wit)
          (readTable_tableEquiv tapes i) hwit_val).trans hq
      · left
        exact ((congrArg (fun f : Transcript Q =>
            AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable (AdaptiveSATBlocks.readTable f a) j0) c u)
          (readTable_tableEquiv checked i)).trans (readTable3_eq (checked i) a j0 c u)).trans
          (Bool.eq_false_iff.mpr hch)
    · rw [unary_weight_le hthresh_le]
      refine hge.trans_eq ?_
      rw [← Finset.card_filter]
      have hdec : eventCount (Fin (t * Q)) (fun idx => chkFlat idx = true) =
          (Finset.univ.filter fun idx : Fin (t * Q) => chkFlat idx = true).card := by
        unfold eventCount; congr 1; ext; simp
      rw [← hdec]
      refine (congrArg (eventCount (Fin t × Fin Q)) (funext fun p => propext ?_)).trans
        (eventCount_equiv finProdFinEquiv (fun idx => chkFlat idx = true))
      exact iff_of_eq (congrArg (· = true) (congrFun (readTable_tableEquiv checked p.1) p.2).symm)
    · have hcorr_eq : correctCount (fun i => out x (tapes i)) checked guess =
          ∑ i : Fin t,
            if rsrEvalOut R A Bq n x (AdaptiveSATBlocks.readTable (tableEquiv t TL tapes) i)
                (AdaptiveSATBlocks.readTable chkFlat i) = guess then 1 else 0 := by
        simp only [correctCount, eventCount, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact if_congr (iff_of_eq (congrArg (· = guess)
          (congrArg₂ (rsrEvalOut R A Bq n x)
            (readTable_tableEquiv tapes i).symm (readTable_tableEquiv checked i).symm))) rfl rfl
      rw [← hcorr_eq]
      exact hmaj

end RSRTwoSidedAdvice

section Corollary2

private theorem replay_run_eq {M : Machine} {O : List Bool → Bool} {input : List Bool} {b : Bool} {T : Nat}
    (hrun : Returns M O input [b] T) (P : Protocol (List Bool) (List Bool))
    (hinit : P.init input = [])
    (hstep : ∀ hist, P.step input hist ((P.batch input hist).map O) =
      hist ++ [O (query M (replay M input hist))])
    (k : Nat) (hk : T ≤ k) :
    report M (replay M input (P.run O input k)) = b := by
  have hprefix : ∀ (j : Nat), (P.run O input j).length = j ∧
      ∀ {c e : M.base.Cfg} {r : Nat} {qs : List (List Bool)},
        Trace (M.step O) M.queryAt c e r qs → replay M input (P.run O input j) = c →
        replay M input (P.run O input (j + r)) = e := by
    intro j
    constructor
    · induction j with
      | zero => simp [Protocol.run, hinit]
      | succ j ih => simp [Protocol.run, hstep, ih]
    · intro c e r qs htr
      induction htr generalizing j with
      | refl => intro hc; simpa using hc
      | @next u v _ r rest step _ ih =>
        intro hu
        have hadv : advance M u (O (query M u)) = v := by
          obtain ⟨l, reg, stk⟩ := u
          cases l with
          | none => cases step
          | some l =>
            cases e : M.calls l <;>
              simp [Machine.step, advance, instruction, query, Turing.FinTM2.step, Turing.TM2.step, e] at step ⊢ <;>
              exact Option.some.inj step
        have hnext : replay M input (P.run O input (j + 1)) = v := by
          simp only [Protocol.run, hstep, Batch.replay_snoc, hu, hadv]
        rw [show j + (r + 1) = (j + 1) + r by omega]
        exact ih (j + 1) hnext
  have hhalt : ∀ (d : M.base.Cfg), d.l = none → ∀ m,
      replay M input (P.run O input (m + 0)) = d → ∀ s, replay M input (P.run O input (m + s)) = d := by
    intro d hd m hm s
    induction s with
    | zero => exact hm
    | succ s ih =>
      rw [show m + (s + 1) = (m + s) + 1 by omega]
      simp only [Protocol.run, hstep, Batch.replay_snoc, ih, advance, hd]
  obtain ⟨d, ran, stop, out⟩ := hrun
  obtain ⟨qs, r, hr, tr⟩ := TraceWithin.of_run M.queryAt ran
  have hat_r : replay M input (P.run O input r) = d := by
    have := (hprefix 0).2 tr (by simp only [Protocol.run, hinit, BitOracleReplay.replay, List.foldl_nil])
    simpa using this
  have hat_k : replay M input (P.run O input k) = d := by
    rw [show k = r + (k - r) by omega]
    exact hhalt d stop r (by simpa using hat_r) (k - r)
  rw [hat_k]; dsimp only [BitOracleReplay.report]; rw [out]; rfl

/-- Transitivity of `BPP` with a `BPP^NP` oracle: `L ∈ BPP^NP` and `K ∈ BPP^L`
imply `K ∈ BPP^NP` (adaptive `M` compiled via `MultiRoundSim.compile_machine`,
then closed under `P^{BPP^SAT} ⊆ BPP^SAT` and `BP · BPP^NP ⊆ BPP^NP`). -/
theorem relativized_bpp_sat_trans {L K : List Bool → Prop}
    (hL : InBPPNP L) (hK : InBPPOracle L K) : InBPPNP K := by
  obtain ⟨M, c, t, hMK⟩ := hK
  choose out hrun herr using hMK
  let P : Protocol (List Bool) (List Bool) :=
    { rounds := fun u => t.eval u.length
      init := fun _ => []
      batch := fun u hist => [query M (replay M u hist)]
      step := fun _ hist ans => hist ++ ans.take 1
      finish := fun u hist => report M (replay M u hist) }
  have hPclock : P.Clocked (id : List Bool → List Bool) := by
    refine ⟨fun _ hist => hist, fun u => t.eval u.length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Writes.input id).length.eval t
    · exact (Writes.input id).length.eval t
    · exact Writes.fixed id []
    · intro O u i hi
      have hlen : ∀ j, (P.run O u j).length = j := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => simp [Protocol.run, P, ih]
      exact (hlen i).le.trans hi
    · let src (z : P.RoundDomain) := frame z.1.1 z.1.2.2
      have hq : Writes src (fun z => query M (replay M z.1.1 z.1.2.2)) :=
        ((Writes.input src).map (g := (BitOracleReplayTM.generator M false).generate) ⟨_, rfl⟩).eq fun z =>
          BitOracleReplayTM.generate M false z.1.1 z.1.2.2
      exact ((Writes.fixed src (unary 1)).append (hq.length.unary.append hq)).eq fun z => by
        simp [P, frameWords, unary]
    · let src (z : P.StepDomain) := frame (frame z.1.1 z.1.2.2.1) z.1.2.2.2
      obtain ⟨hfh, hans⟩ := read_frame (s := src) (w := fun z => frame z.1.1 z.1.2.2.1)
        (r := fun z => z.1.2.2.2) (Writes.input src)
      obtain ⟨_, hhist⟩ := read_frame (s := src) (w := fun z => z.1.1)
        (r := fun z => z.1.2.2.1) hfh
      exact hhist.append (hans.take (Counts.constant src 1))
    · let src (z : P.FinalDomain) := frame z.1.1 z.1.2
      exact ((Writes.input src).map (g := (BitOracleReplayTM.generator M true).generate) ⟨_, rfl⟩).eq fun z =>
        BitOracleReplayTM.generate M true z.1.1 z.1.2
  obtain ⟨M', clk, hSim⟩ := MultiRoundSim.compile_machine hPclock
  let K' (u : List Bool) : Prop := P.eval (characteristic L) u = true
  obtain ⟨outM, traceM, htrM, hM'eq⟩ := hSim (characteristic L)
  have hComp : ComputesIn M' L clk (fun u => [characteristic K' u]) := fun u => by
    obtain ⟨d, ran, stop, hout⟩ := returns_of_traced (htrM u)
    refine ⟨d, ran, stop, hout.trans ((hM'eq u).2.trans ?_)⟩
    simp [K', characteristic]
  have hK' : BPPWithSAT K' := H2Closure.relativized_bpp_closed (bpp_np_iff_sat.mp hL) M' clk hComp
  obtain ⟨F, hF⟩ := Writes.input (id : List Bool → List Bool)
  have hRed : RandomReduction K K' := by
    refine ⟨F, c, fun w => ?_⟩
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hne => ?_)).trans (herr w)
    have hlen : w.length ≤ (beforeInput w r).length := by
      simp only [beforeInput, frame, List.length_append, ThresholdEncoding.unary_length]
      omega
    have hev : P.eval (characteristic L) (beforeInput w r) = out w r :=
      replay_run_eq (hrun w r) P rfl (fun _ => rfl) _ (nat_polynomial_eval_monotone t hlen)
    have hch : characteristic K' (F.generate (beforeInput w r)) = out w r := by
      rw [show F.generate (beforeInput w r) = beforeInput w r from hF (beforeInput w r)]
      unfold characteristic; cases ho : out w r <;> simp [K', hev, ho]
    rwa [hch] at hne
  exact bpp_np_iff_sat.mpr (RandomQuery.closed K K' hRed hK')

/-- Zero-error collapse from `PH = Σ₂^p = BPP^NP` (without requiring `⊕P ⊆ BPP^NP_∥`):
`PH = ZPP^NP = RestartSAT`. -/
theorem zpp_np_of_ph_eq_sigma_two_bpp
    (hSig : InPH = InSigmaTwo) (hBPP : InPH = InBPPNP) :
    InPH = InZPPNP ∧ InZPPNP = PrefixSearch.RestartSAT := by
  have hph_zpp : InPH = InZPPNP := by
    funext K; apply propext
    refine ⟨fun hK => ?_, zpp_np_ph⟩
    have hK_sat : BPPWithSAT K := bpp_np_iff_sat.mp (hBPP ▸ hK)
    have hans_ph : InPH (answerLanguage K) := sat_bpp_in_ph (answer_bpp hK_sat)
    have hans_sig : InSigmaTwo (answerLanguage K) := hSig ▸ hans_ph
    obtain ⟨R, defn, ver, phExt⟩ := PrefixSearch.SecondLevel.certificates hans_sig
    have hExt_sat : BPPWithSAT R.extendible := bpp_np_iff_sat.mp (hBPP ▸ phExt)
    obtain ⟨A, runs, acc⟩ := PrefixSearch.Tester.amplified R hExt_sat
    obtain ⟨M, time, finds⟩ := PrefixSearch.Loop.finds A R runs (A.reliable R acc defn)
    exact zpp_np_iff_restart_sat.mpr (PrefixSearch.verify_candidate defn ver finds)
  exact ⟨hph_zpp, zpp_np_eq_restart_sat⟩

/-- Core collapse helper: if `L` is low for `Σ₂^p`, `PH ⊆ BPP^L`, and `L ∈ BPP^NP`,
then `PH = Σ₂^p = Π₂^p = ZPP^NP = BPP^NP`. -/
theorem collapse_of_low_and_bpp {L : List Bool → Prop}
    (hLow : LowForSigmaTwo L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBPP : InBPPNP L) : Corollary2Collapse := by
  have hph_sig : InPH = InSigmaTwo :=
    funext fun K => propext ⟨fun hK => hLow K (bpp_oracle_subset_sigma_two_oracle (hPH K hK)).1, sigma_two_ph⟩
  have hsig_pi : InSigmaTwo = InPiTwo :=
    funext fun K => propext
      ⟨fun hK => hLow (fun w => ¬ K w) (bpp_oracle_subset_sigma_two_oracle (hPH K (sigma_two_ph hK))).2,
       fun hK => hLow K (bpp_oracle_subset_sigma_two_oracle (hPH K (pi_two_ph hK))).1⟩
  have hph_bpp : InPH = InBPPNP :=
    funext fun K => propext
      ⟨fun hK => relativized_bpp_sat_trans hBPP (hPH K hK),
       fun hK => sat_bpp_in_ph (bpp_np_iff_sat.mp hK)⟩
  obtain ⟨hph_zpp, _⟩ := zpp_np_of_ph_eq_sigma_two_bpp hph_sig hph_bpp
  exact ⟨hph_sig, hsig_pi, hsig_pi.symm.trans (hph_sig.symm.trans hph_zpp),
    hph_zpp.symm.trans hph_bpp⟩

/-- **Corollary 2 (§B.11.2)**:
if `L` has a uniform non-adaptive randomized self-reduction with input-independent
per-slot marginals, is uniformly checkable, satisfies `PH ⊆ BPP^L`, and lies in
`BPP^NP_∥`, then under `ArvindKoblerNPMVLowness`,
`PH = Σ₂^p = Π₂^p = ZPP^NP = BPP^NP`. -/
theorem localCert_corollary2 {L : List Bool → Prop}
    (hak : ArvindKoblerNPMVLowness)
    (hRSR : NonAdaptiveRSR L) (hchk : UniformCheckable L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBatch : InBPPNPBatch L) : Corollary2Collapse :=
  collapse_of_low_and_bpp (hak L hchk (rsr_batch_two_sided_advice hRSR hBatch)) hPH
    (batch_upper hBatch)

/-- **Corollary 2 (full `H2Collapse` when `PH ⊆ BP · L`)**:
upgrading `Corollary2Collapse` to include `BPP^NP_∥` and `RestartSAT`. -/
theorem localCert_corollary2_with_bp {L : List Bool → Prop}
    (hak : ArvindKoblerNPMVLowness)
    (hRSR : NonAdaptiveRSR L) (hchk : UniformCheckable L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBP : ∀ K : List Bool → Prop, InPH K → RandomReduction K L)
    (hBatch : InBPPNPBatch L) : H2Collapse := by
  have c2 := localCert_corollary2 hak hRSR hchk hPH hBatch
  have hph_batch : InPH = InBPPNPBatch :=
    funext fun K => propext
      ⟨fun hK => batch_np_iff_sat.mpr (RandomQuery.batch_closed K L (hBP K hK) (batch_np_iff_sat.mp hBatch)),
       fun hK => sat_bpp_in_ph (bpp_np_iff_sat.mp (batch_upper hK))⟩
  have hph_zpp : InPH = InZPPNP := c2.1.trans (c2.2.1.trans c2.2.2.1)
  have hph_bpp : InPH = InBPPNP := hph_zpp.trans c2.2.2.2
  exact ⟨c2.1, c2.2.1, c2.2.2.1, zpp_np_eq_restart_sat,
    zpp_np_eq_restart_sat.symm.trans (hph_zpp.symm.trans hph_batch),
    hph_batch.symm.trans hph_bpp⟩

/-- **Corollary 2 (unconditional `NPSV/poly` variant)**:
replacing `ArvindKoblerNPMVLowness` and `NonAdaptiveRSR` with `InNPSVPoly L`
(via the unconditionally formalized Arvind–Köbler Theorem 20, `ak_thm20_low`). -/
theorem localCert_corollary2_npsv {L : List Bool → Prop}
    (hchk : UniformCheckable L) (hnpsv : InNPSVPoly L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBPP : InBPPNP L) : Corollary2Collapse :=
  collapse_of_low_and_bpp (ak_thm20_low hchk hnpsv) hPH hBPP

/-- **Corollary 2 (unconditional `NPSV/poly` full `H2Collapse` when `PH ⊆ BP · L`)**. -/
theorem localCert_corollary2_npsv_with_bp {L : List Bool → Prop}
    (hchk : UniformCheckable L) (hnpsv : InNPSVPoly L)
    (hPH : ∀ K : List Bool → Prop, InPH K → InBPPOracle L K)
    (hBP : ∀ K : List Bool → Prop, InPH K → RandomReduction K L)
    (hBatch : InBPPNPBatch L) : H2Collapse := by
  have c2 := localCert_corollary2_npsv hchk hnpsv hPH (batch_upper hBatch)
  have hph_batch : InPH = InBPPNPBatch :=
    funext fun K => propext
      ⟨fun hK => batch_np_iff_sat.mpr (RandomQuery.batch_closed K L (hBP K hK) (batch_np_iff_sat.mp hBatch)),
       fun hK => sat_bpp_in_ph (bpp_np_iff_sat.mp (batch_upper hK))⟩
  have hph_zpp : InPH = InZPPNP := c2.1.trans (c2.2.1.trans c2.2.2.1)
  have hph_bpp : InPH = InBPPNP := hph_zpp.trans c2.2.2.2
  exact ⟨c2.1, c2.2.1, c2.2.2.1, zpp_np_eq_restart_sat,
    zpp_np_eq_restart_sat.symm.trans (hph_zpp.symm.trans hph_batch),
    hph_batch.symm.trans hph_bpp⟩

end Corollary2

end NPOracle.LocalCert
