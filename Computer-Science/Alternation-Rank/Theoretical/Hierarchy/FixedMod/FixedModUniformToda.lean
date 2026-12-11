import Theoretical.Hierarchy.FixedMod.FixedModUniform
import Theoretical.Hierarchy.Field.PrimeModPrefix
import Theoretical.Hierarchy.Toda.TodaHierarchy
import Theoretical.Hierarchy.Advice.ShiftBatch
import Theoretical.Hierarchy.Advice.BatchReplayFinish
import Theoretical.Hierarchy.Toda.TodaH1

open scoped BigOperators

namespace NPOracle.FixedModUniform

open SATQueryCertificate BitOracleTime BitEmit FixedModCounting BinaryResidue
  PrimeModReadout TodaExistential Quantifiers TodaExistential.Timed
  ParityIsolation AdaptiveSATBlocks RawSATBatch
open Polynomial (C X eval_add eval_mul eval_comp eval_C eval_X eval_one)

/-! ### Small transcript/combinatorial helpers -/

def castTranscript {m n : Nat} (h : m = n) (t : Transcript m) : Transcript n :=
  fun i => t (Fin.cast h.symm i)

theorem ofFn_castTranscript {m n : Nat} (h : m = n) (t : Transcript m) :
    List.ofFn (castTranscript h t) = List.ofFn t := by
  subst h; rfl

theorem tests_pull {A B : Type} {s : A → List Bool} {t : B → List Bool} {f : A → Bool}
    (h : Tests s f) (u : B → A) (hu : Writes t (fun b => s (u b))) :
    Tests t (fun b => f (u b)) :=
  Writes.pull h u hu

private theorem readPair_append {m n : Nat} (a : Transcript m) (b : Transcript n) :
    readPair (m := m) (n := n) (Fin.append a b) = (a, b) := by
  ext i <;> simp [readPair]

private theorem append_readPair {m n : Nat} (x : Transcript (m + n)) :
    Fin.append (readPair (m := m) (n := n) x).1 (readPair (m := m) (n := n) x).2 = x := by
  funext i
  refine Fin.addCases (fun a => by simp [readPair]) (fun a => by simp [readPair]) i

private theorem readTable_mk {m n : Nat} (f : Fin m → Transcript n) (i : Fin m) :
    readTable (m := m) (n := n)
      (fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) i = f i := by
  funext j
  change f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = f i j
  rw [Equiv.symm_apply_apply]

private theorem mk_readTable {m n : Nat} (x : Transcript (m * n)) :
    (fun k => readTable x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = x := by
  funext k
  change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
  rw [Equiv.apply_symm_apply]

private def pairEquiv (m n : Nat) : Transcript (m + n) ≃ Transcript m × Transcript n where
  toFun := readPair
  invFun p := Fin.append p.1 p.2
  left_inv := append_readPair
  right_inv p := readPair_append p.1 p.2

private def tableEquiv (m n : Nat) : Transcript (m * n) ≃ (Fin m → Transcript n) where
  toFun := readTable
  invFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv := mk_readTable
  right_inv f := funext (readTable_mk f)

private def extraBatch (n : Nat) : Type :=
  Fin 9 → (k : Fin (n + 3)) → (r : Fin (n + 3)) → k.val ≤ r.val → Transcript (n + 1)

private instance extraBatchFintype (n : Nat) : Fintype (extraBatch n) :=
  inferInstanceAs (Fintype (Fin 9 → (k : Fin (n + 3)) → (r : Fin (n + 3)) → k.val ≤ r.val → Transcript (n + 1)))

private def extraCoins : Quantifiers → Type
  | .done => Unit
  | .existsBits n rest | .forallBits n rest =>
    (Fin (2 * rounds n) → extraCoins rest) × (extraBatch n × extraBatch n)

private instance extraCoinsFintype : (qs : Quantifiers) → Fintype (extraCoins qs)
  | .done => inferInstanceAs (Fintype Unit)
  | .existsBits n rest | .forallBits n rest =>
    letI := extraCoinsFintype rest
    inferInstanceAs (Fintype ((Fin (2 * rounds n) → extraCoins rest) × (extraBatch n × extraBatch n)))

private def encodeRow {n : Nat} (r : ParityIsolation.Row n) : Transcript (n + 1) :=
  Fin.append (fun i => boolBit (r.1 i)) (fun _ => boolBit r.2)

private theorem fieldBit_boolBit (z : ZMod 2) : fieldBit (boolBit z) = z := by
  have hv := ZMod.val_lt z
  have he := ZMod.natCast_zmod_val z
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with h | h
  · have hz : z = 0 := by simpa [h] using he.symm
    subst hz; rfl
  · have hz : z = 1 := by simpa [h] using he.symm
    subst hz; rfl

private theorem boolBit_fieldBit (b : Bool) : boolBit (fieldBit b) = b := by
  cases b <;> decide

private theorem decodeRow_encodeRow {n : Nat} (r : ParityIsolation.Row n) :
    decodeRow (encodeRow r) = r := by
  ext i <;> simp [decodeRow, encodeRow, readPair]

private theorem encodeRow_decodeRow {n : Nat} (t : Transcript (n + 1)) :
    encodeRow (decodeRow t) = t := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [encodeRow, decodeRow, readPair]
  · simp [encodeRow, decodeRow, readPair, Fin.eq_zero a]

private def batchEquiv (n : Nat) : Transcript (batchTapeLen n) ≃ BatchTape n × extraBatch n where
  toFun t := (decodeBatchTape t, fun copy k r _ =>
    readTable (readTable (readTable t copy) k) r)
  invFun p :=
    (tableEquiv 9 _).symm fun copy =>
      (tableEquiv (n + 3) _).symm fun k =>
        (tableEquiv (n + 3) (n + 1)).symm fun r =>
          if h : r.val < k.val then encodeRow (p.1 copy k ⟨r.val, h⟩)
          else p.2 copy k r (Nat.le_of_not_gt h)
  left_inv t := by
    apply (tableEquiv 9 _).injective; funext copy
    simp only [Equiv.apply_symm_apply]
    apply (tableEquiv (n + 3) _).injective; funext k
    simp only [Equiv.apply_symm_apply]
    apply (tableEquiv (n + 3) (n + 1)).injective; funext r
    simp only [Equiv.apply_symm_apply]
    by_cases h : r.val < k.val
    · simp only [dite_eq_left h, decodeBatchTape]
      exact encodeRow_decodeRow _
    · simp only [dite_eq_right h]; rfl
  right_inv p := by
    obtain ⟨bt, ex⟩ := p
    have hrw {a b : Nat} (f : Fin a → Transcript b) (i : Fin a) :
        readTable ((tableEquiv a b).symm f) i = f i :=
      congrFun ((tableEquiv a b).apply_symm_apply f) i
    apply Prod.ext
    · funext copy k r
      change decodeRow (readTable (readTable (readTable ((tableEquiv 9 _).symm _) copy) k)
        ⟨r.val, r.isLt.trans k.isLt⟩) = bt copy k r
      rw [hrw, hrw, hrw]
      dsimp only
      rw [dite_eq_left r.isLt]
      exact decodeRow_encodeRow _
    · funext copy k r hr
      change readTable (readTable (readTable ((tableEquiv 9 _).symm _) copy) k) r = ex copy k r hr
      rw [hrw, hrw, hrw]
      dsimp only
      rw [dite_eq_right (Nat.not_lt.mpr hr)]

private def doubleEquiv (n : Nat) :
    Transcript (doubleTapeLen n) ≃ DoubleTape n × (extraBatch n × extraBatch n) where
  toFun t :=
    let p := pairEquiv (batchTapeLen n) (batchTapeLen n) t
    let ba := batchEquiv n p.1
    let bb := batchEquiv n p.2
    ((ba.1, bb.1), (ba.2, bb.2))
  invFun p :=
    (pairEquiv _ _).symm ((batchEquiv n).symm (p.1.1, p.2.1), (batchEquiv n).symm (p.1.2, p.2.2))
  left_inv t := by
    dsimp only
    rw [(batchEquiv n).symm_apply_apply, (batchEquiv n).symm_apply_apply]
    exact (pairEquiv _ _).symm_apply_apply t
  right_inv p := by
    obtain ⟨⟨b1, b2⟩, ⟨e1, e2⟩⟩ := p
    dsimp only
    rw [(pairEquiv _ _).apply_symm_apply, (batchEquiv n).apply_symm_apply,
      (batchEquiv n).apply_symm_apply]

private def coinStepEquiv (n sLen : Nat) {S E : Type} (dec : Transcript sLen → S)
    (eS : Transcript sLen ≃ S × E) (hdec : ∀ t, (eS t).1 = dec t) :
    Transcript (2 * rounds n * sLen + doubleTapeLen n) ≃
      (AmplifiedSeed S n × DoubleTape n) × ((Fin (2 * rounds n) → E) × (extraBatch n × extraBatch n)) where
  toFun t :=
    let p := pairEquiv (2 * rounds n * sLen) (doubleTapeLen n) t
    let de := doubleEquiv n p.2
    ((fun i => dec (tableEquiv _ _ p.1 i), de.1), (fun i => (eS (tableEquiv _ _ p.1 i)).2, de.2))
  invFun p :=
    (pairEquiv _ _).symm
      ((tableEquiv _ _).symm fun i => eS.symm (p.1.1 i, p.2.1 i),
       (doubleEquiv n).symm (p.1.2, p.2.2))
  left_inv t := by
    dsimp only
    rw [(doubleEquiv n).symm_apply_apply]
    have h1 : (fun i => eS.symm (dec (tableEquiv _ _ (pairEquiv _ _ t).1 i),
        (eS (tableEquiv _ _ (pairEquiv _ _ t).1 i)).2)) =
        tableEquiv _ _ (pairEquiv _ _ t).1 := funext fun i => by rw [← hdec, eS.symm_apply_apply]
    rw [h1, (tableEquiv _ _).symm_apply_apply]
    exact (pairEquiv _ _).symm_apply_apply t
  right_inv p := by
    obtain ⟨⟨amp, dbl⟩, ⟨ea, ed⟩⟩ := p
    dsimp only
    rw [(pairEquiv _ _).apply_symm_apply, (doubleEquiv n).apply_symm_apply,
      (tableEquiv _ _).apply_symm_apply]
    simp only [← hdec, eS.apply_symm_apply]

private def coinEquiv : (qs : Quantifiers) →
    { e : Transcript (coinLen qs) ≃ Seed qs × extraCoins qs // ∀ t, (e t).1 = decodeCoin qs t }
  | .done =>
    ⟨{ toFun := fun _ => ((), ())
       invFun := fun _ i => i.elim0
       left_inv := fun _ => funext fun i => i.elim0
       right_inv := fun ⟨⟨⟩, ⟨⟩⟩ => rfl }, fun _ => rfl⟩
  | .existsBits n rest | .forallBits n rest =>
    let ⟨eR, hR⟩ := coinEquiv rest
    ⟨coinStepEquiv n (coinLen rest) (decodeCoin rest) eR hR, fun _ => rfl⟩

/-! ### Exact counting correspondence for `evalBlock`, `evalFlat`, `evalPrefix` -/

private theorem eventCount_sum_elim {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    eventCount (α ⊕ β) (Sum.elim P Q) = eventCount α P + eventCount β Q := by
  let es : {s // Sum.elim P Q s} ≃ {a // P a} ⊕ {b // Q b} :=
    { toFun := fun | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩ | ⟨.inr b, hb⟩ => .inr ⟨b, hb⟩
      invFun := fun | .inl a => ⟨.inl a.1, a.2⟩ | .inr b => ⟨.inr b.1, b.2⟩
      left_inv := fun ⟨s, _⟩ => by cases s <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [eventCount_card, Nat.card_congr es, Nat.card_sum]
  change Nat.card {a // P a} + Nat.card {b // Q b} = _
  rw [← eventCount_card, ← eventCount_card]

private theorem eventCount_forall_fin {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (P : ι → α → Prop) :
    eventCount (ι → α) (fun f => ∀ i, P i (f i)) = ∏ i, eventCount α (P i) := by
  let ep : {f : ι → α // ∀ i, P i (f i)} ≃ ∀ i, {a : α // P i a} :=
    ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [eventCount_card, Nat.card_congr ep, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => (eventCount_card α (P i)).symm

private theorem eventCount_prod_filter {α β : Type} [Fintype α] [Fintype β]
    (P : α → Bool) (Q : α → β → Prop) :
    eventCount (α × β) (fun x => P x.1 = true ∧ Q x.1 x.2) =
      ∑ a : α, if P a = true then eventCount β (Q a) else 0 := by
  classical
  simp only [eventCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a = true <;> simp [h]

private theorem evalBlock_count {p wLen : Nat} {W : Type} [Fintype W]
    (vT : Transcript wLen → Bool) (vW : W → Bool)
    (hcnt : eventCount (Transcript wLen) (fun t => vT t = true) =
      eventCount W (fun w => vW w = true)) (g : Bool) :
    eventCount (Transcript (blockLen p wLen)) (fun t => evalBlock p wLen vT g t = true) =
      eventCount (PrimeModReadout.Block p W) (fun b => blockVerify vW g b = true) := by
  let eSplit : Transcript (blockLen p wLen) ≃
      Transcript (tagBits p + (p - 1) * wLen) ⊕
      (Transcript (tagBits p) × (Fin (p - 1) → Transcript wLen)) :=
    { toFun := fun t =>
        let pr := pairEquiv 1 (tagBits p + (p - 1) * wLen) t
        if pr.1 0 then
          let rr := pairEquiv (tagBits p) ((p - 1) * wLen) pr.2
          .inr (rr.1, tableEquiv (p - 1) wLen rr.2)
        else .inl pr.2
      invFun := fun
        | .inl rest => (pairEquiv _ _).symm (fun _ => false, rest)
        | .inr (tb, cs) => (pairEquiv _ _).symm
            (fun _ => true, (pairEquiv _ _).symm (tb, (tableEquiv _ _).symm cs))
      left_inv := fun t => by
        obtain ⟨⟨fl, rest⟩, rfl⟩ := (pairEquiv 1 (tagBits p + (p - 1) * wLen)).symm.surjective t
        dsimp only
        rw [(pairEquiv _ _).apply_symm_apply]
        have hfl : (fun _ : Fin 1 => fl 0) = fl := funext fun i => by rw [Fin.eq_zero i]
        cases h : fl 0
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (pairEquiv 1 (tagBits p + (p - 1) * wLen)).symm
          exact Prod.ext (funext fun i => by rw [Fin.eq_zero i]; exact h.symm) rfl
        · simp only [h, ↓reduceIte]
          apply congrArg (pairEquiv 1 (tagBits p + (p - 1) * wLen)).symm
          refine Prod.ext (funext fun i => by rw [Fin.eq_zero i]; exact h.symm) ?_
          rw [(tableEquiv (p - 1) wLen).symm_apply_apply]
          exact (pairEquiv (tagBits p) ((p - 1) * wLen)).symm_apply_apply rest
      right_inv := fun s => by
        cases s with
        | inl rest => dsimp only; rw [(pairEquiv _ _).apply_symm_apply]; rfl
        | inr q =>
          dsimp only
          rw [(pairEquiv _ _).apply_symm_apply]
          dsimp only [↓reduceIte]
          rw [(pairEquiv _ _).apply_symm_apply, (tableEquiv _ _).apply_symm_apply]
          rfl }
  let L0 (rest : Transcript (tagBits p + (p - 1) * wLen)) : Prop := allFalse rest = true ∧ (!g) = true
  let R0 (q : Transcript (tagBits p) × (Fin (p - 1) → Transcript wLen)) : Prop :=
    (binaryValue q.1 < p - 1 ∧ ((!g) = true ∨ binaryValue q.1 = 0)) ∧ ∀ j, vT (q.2 j) = true
  rw [eventCount_congr_equiv eSplit (Q := Sum.elim L0 R0) (by
    intro t
    dsimp only [evalBlock, eSplit, Equiv.coe_fn_mk, pairEquiv, tableEquiv]
    by_cases hfl : (readPair (m := 1) (n := tagBits p + (p - 1) * wLen) t).1 0 = true <;>
      simp [hfl, L0, R0, List.all_eq_true])]
  have hrhs : eventCount (PrimeModReadout.Block p W) (fun b => blockVerify vW g b = true) =
      eventCount Unit (fun _ => (!g) = true) +
      eventCount (Fin (p - 1) × (Fin (p - 1) → W))
        (fun q => ((!g) = true ∨ q.1.val = 0) ∧ ∀ j, vW (q.2 j) = true) := by
    rw [← eventCount_sum_elim]
    congr 1; funext b; cases b with
    | inl u => rfl
    | inr q => simp [blockVerify, List.all_eq_true]
  rw [eventCount_sum_elim, hrhs]
  congr 1
  · cases g
    · have : L0 = fun rest => allFalse rest = true := funext fun rest => propext (by simp [L0])
      rw [this, eventCount_allFalse]; simp [eventCount]
    · simp [L0, eventCount]
  · change eventCount (Transcript (tagBits p) × (Fin (p - 1) → Transcript wLen))
        (fun q => (binaryValue q.1 < p - 1 ∧ ((!g) = true ∨ binaryValue q.1 = 0)) ∧
          ∀ j : Fin (p - 1), vT (q.2 j) = true) =
      eventCount (Fin (p - 1) × (Fin (p - 1) → W))
        (fun q => ((!g) = true ∨ q.1.val = 0) ∧ ∀ j : Fin (p - 1), vW (q.2 j) = true)
    rw [eventCount_prod_and
        (fun tb : Transcript (tagBits p) => binaryValue tb < p - 1 ∧ ((!g) = true ∨ binaryValue tb = 0))
        (fun cs : Fin (p - 1) → Transcript wLen => ∀ j, vT (cs j) = true),
      eventCount_prod_and (fun tag : Fin (p - 1) => (!g) = true ∨ tag.val = 0)
        (fun cs : Fin (p - 1) → W => ∀ j, vW (cs j) = true),
      eventCount_forall_fin (fun _ : Fin (p - 1) => fun x => vT x = true),
      eventCount_forall_fin (fun _ : Fin (p - 1) => fun x => vW x = true), hcnt]
    congr 1
    have htb : p - 1 ≤ 2 ^ tagBits p := (Nat.sub_le p 1).trans (Nat.le_pow_clog (by decide) p)
    let et : {tb : Transcript (tagBits p) // binaryValue tb < p - 1 ∧ ((!g) = true ∨ binaryValue tb = 0)} ≃
        {tag : Fin (p - 1) // (!g) = true ∨ tag.val = 0} :=
      { toFun := fun x => ⟨⟨binaryValue x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y => ⟨binaryTranscript (tagBits p) y.1.val, by
          rw [binaryValue_encode, Nat.mod_eq_of_lt (y.1.isLt.trans_le htb)]
          exact ⟨y.1.isLt, y.2⟩⟩
        left_inv := fun x => Subtype.ext (encode_binaryValue x.1)
        right_inv := fun y => Subtype.ext (Fin.ext (by
          change binaryValue (binaryTranscript (tagBits p) y.1.val) = y.1.val
          rw [binaryValue_encode, Nat.mod_eq_of_lt (y.1.isLt.trans_le htb)])) }
    rw [eventCount_card, eventCount_card, Nat.card_congr et]

private theorem evalFlat_count {p slots wLen : Nat} {W : Type} [Fintype W]
    (vT : Fin slots → Transcript wLen → Bool) (vW : Fin slots → W → Bool)
    (hcnt : ∀ i, eventCount (Transcript wLen) (fun t => vT i t = true) =
      eventCount W (fun w => vW i w = true))
    (out : Transcript slots → Bool) :
    eventCount (Transcript (flatLen p slots wLen)) (fun t => evalFlat p slots wLen vT out t = true) =
      eventCount (FlatWitness p slots W) (fun w => flatVerify vW out w = true) := by
  let e : Transcript (flatLen p slots wLen) ≃
      Transcript slots × (Fin slots → Transcript (blockLen p wLen)) :=
    (pairEquiv slots _).trans (Equiv.prodCongr (Equiv.refl _) (tableEquiv _ _))
  rw [eventCount_congr_equiv e
    (Q := fun q => out q.1 = true ∧ ∀ i, evalBlock p wLen (vT i) (q.1 i) (q.2 i) = true) (by
      intro t
      change (out (readPair t).1 && (List.ofFn fun i => evalBlock p wLen (vT i) ((readPair t).1 i)
          (readTable (readPair t).2 i)).all id) = true ↔ _
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index,
        forall_apply_eq_imp_iff]
      rfl)]
  have hrhs : eventCount (FlatWitness p slots W) (fun w => flatVerify vW out w = true) =
      eventCount (Transcript slots × (Fin slots → PrimeModReadout.Block p W))
        (fun w => out w.1 = true ∧ ∀ i, blockVerify (vW i) (w.1 i) (w.2 i) = true) := by
    congr 1; funext w; simp [flatVerify, List.all_eq_true]
  rw [hrhs,
    eventCount_prod_filter out
      (fun (g : Transcript slots) (bs : Fin slots → Transcript (blockLen p wLen)) =>
        ∀ i, evalBlock p wLen (vT i) (g i) (bs i) = true),
    eventCount_prod_filter out
      (fun (g : Transcript slots) (bs : Fin slots → PrimeModReadout.Block p W) =>
        ∀ i, blockVerify (vW i) (g i) (bs i) = true)]
  refine Finset.sum_congr rfl fun g _ => ?_
  split
  · rw [eventCount_forall_fin (α := Transcript (blockLen p wLen))
        (fun i b => evalBlock p wLen (vT i) (g i) b = true),
      eventCount_forall_fin (α := PrimeModReadout.Block p W)
        (fun i b => blockVerify (vW i) (g i) b = true)]
    exact Finset.prod_congr rfl fun i _ => evalBlock_count (vT i) (vW i) (hcnt i) (g i)
  · rfl

private theorem evalTensor_count {n wLen : Nat} {W : Type} [Fintype W]
    (vT : Transcript n → Transcript wLen → Bool) (vW : Transcript n → W → Bool)
    (hcnt : ∀ x, eventCount (Transcript wLen) (fun t => vT x t = true) =
      eventCount W (fun w => vW x w = true))
    (tape : Transcript (batchTapeLen n)) (i : Fin (Slots n)) :
    eventCount (Transcript (n + wLen)) (fun t => evalTensor n wLen vT tape i t = true) =
      eventCount (Transcript n × W) (fun w => isolateVerify vW (decodeBatchTape tape) i w = true) := by
  let ck := (finProdFinEquiv (m := 9) (n := n + 3)).symm i
  let P (x : Transcript n) : Bool := decide (hashValue (decodeBatchTape tape ck.1 ck.2) (assignmentVector x) = 0)
  rw [eventCount_congr_equiv (pairEquiv n wLen)
    (Q := fun q => P q.1 = true ∧ vT q.1 q.2 = true) (by
      intro t
      dsimp only [evalTensor, pairEquiv, Equiv.coe_fn_mk, P, ck]
      split <;> rename_i h <;> simp only [h, decide_true, decide_false, true_and, false_and,
        Bool.false_eq_true])]
  have hrhs : eventCount (Transcript n × W) (fun w => isolateVerify vW (decodeBatchTape tape) i w = true) =
      eventCount (Transcript n × W) (fun w => P w.1 = true ∧ vW w.1 w.2 = true) := by
    congr 1; funext w
    dsimp only [isolateVerify, tensorVerify, P, ck]
    split <;> rename_i h <;> simp only [h, decide_true, decide_false, true_and, false_and,
      Bool.false_eq_true]
  rw [hrhs, eventCount_prod_filter P (fun x w => vT x w = true),
    eventCount_prod_filter P (fun x w => vW x w = true)]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> [exact hcnt x; rfl]

private theorem evalExistsStep_count {p n sLen wLen : Nat} {S W : Type} [Fintype W]
    (dec : Transcript sLen → S)
    (vT : Transcript sLen → Transcript n → Transcript wLen → Bool)
    (vW : S → Transcript n → W → Bool)
    (hcnt : ∀ s x, eventCount (Transcript wLen) (fun t => vT s x t = true) =
      eventCount W (fun w => vW (dec s) x w = true))
    (coins : Transcript (2 * rounds n * sLen + doubleTapeLen n)) :
    eventCount (Transcript (existsWitLen p n wLen))
      (fun t => evalExistsStep p n sLen wLen vT coins t = true) =
      eventCount (ExistsWitness p n W) (fun w => existsStep vW
        (fun i => dec (readTable (readPair (m := 2 * rounds n * sLen) coins).1 i),
          decodeDoubleTape (readPair (m := 2 * rounds n * sLen) coins).2) w = true) := by
  let amp := (readPair (m := 2 * rounds n * sLen) (n := doubleTapeLen n) coins).1
  let dbl := (readPair (m := 2 * rounds n * sLen) (n := doubleTapeLen n) coins).2
  let t1 := (readPair (m := batchTapeLen n) (n := batchTapeLen n) dbl).1
  let t2 := (readPair (m := batchTapeLen n) (n := batchTapeLen n) dbl).2
  let ampT := evalAmplify p n sLen wLen vT amp
  let ampW := amplify (p := p) vW (fun i => dec (readTable amp i))
  have hamp (x : Transcript n) :
      eventCount (Transcript (flatLen p (2 * rounds n) wLen)) (fun t => ampT x t = true) =
      eventCount (FlatWitness p (2 * rounds n) W) (fun w => ampW x w = true) :=
    evalFlat_count _ _ (fun k => hcnt (readTable amp k) x) majority
  have hiso (j : Fin 2) :
      eventCount (Transcript (flatLen p (Slots n) (n + flatLen p (2 * rounds n) wLen)))
        (fun t => evalFlat p (Slots n) _ (evalTensor n _ ampT (if j.val = 0 then t1 else t2))
          (fun ans => (List.ofFn ans).any id) t = true) =
      eventCount (IsolationWitness p n (FlatWitness p (2 * rounds n) W))
        (fun w => modExistentialVerifier ampW
          (if j.val = 0 then (decodeDoubleTape dbl).1 else (decodeDoubleTape dbl).2) w = true) := by
    have hbt : decodeBatchTape (if j.val = 0 then t1 else t2) =
        (if j.val = 0 then (decodeDoubleTape dbl).1 else (decodeDoubleTape dbl).2) := by
      split <;> rfl
    rw [← hbt]
    exact evalFlat_count _ _ (fun i => evalTensor_count ampT ampW hamp _ i) _
  exact evalFlat_count _ _ hiso (fun r => r 0 || r 1)

private theorem evalPrefix_count (p : Nat) (qs : Quantifiers)
    (body : List Bool → Bool) (coins : Transcript (coinLen qs)) :
    eventCount (Transcript (witLen p qs)) (fun t => evalPrefix p qs body coins t = true) =
      eventCount (PrefixWitness p qs)
        (fun w => prefixVerifier p qs (fun a => body (flatAssign qs a)) (decodeCoin qs coins) w = true) := by
  induction qs generalizing body with
  | done =>
    let e : Transcript 0 ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ i => i.elim0,
        left_inv := fun _ => funext fun i => i.elim0, right_inv := fun ⟨⟩ => rfl }
    exact eventCount_congr_equiv e (fun _ => Iff.rfl)
  | existsBits n rest ih =>
    exact evalExistsStep_count (decodeCoin rest)
      (fun s x w => evalPrefix p rest (fun tail => body (List.ofFn x ++ tail)) s w)
      (fun s x w => prefixVerifier p rest (fun ys => body (List.ofFn x ++ flatAssign rest ys)) s w)
      (fun s x => ih (fun tail => body (List.ofFn x ++ tail)) s) coins
  | forallBits n rest ih =>
    refine evalFlat_count (slots := 1) _ _ (fun _ => ?_) (fun r => !r 0)
    refine evalExistsStep_count (decodeCoin rest) _ _ (fun s x => ?_) coins
    exact evalFlat_count (slots := 1) _ _
      (fun _ => ih (fun tail => body (List.ofFn x ++ tail)) s) (fun r => !r 0)

/-! ### `BitEmit` clocks for `evalFlat`, `evalPrefix`, and `Description.accepts` -/

private theorem coinLen_eval (B : Blocks) (n : Nat) :
    coinLen (B.instantiate n) = (coinPoly B).eval n := by
  induction B with
  | done => simp [Blocks.instantiate, coinLen, coinPoly]
  | existsBits q rest ih | forallBits q rest ih =>
    simp only [Blocks.instantiate, coinLen, coinPoly, doubleTapeLen, batchTapeLen, doubleTapePoly,
      rounds, eval_add, eval_mul, eval_C, ih]
    ring

private theorem witLen_eval (p : Nat) (B : Blocks) (n : Nat) :
    witLen p (B.instantiate n) = (witPoly p B).eval n := by
  induction B with
  | done => simp [Blocks.instantiate, witLen, witPoly]
  | existsBits q rest ih | forallBits q rest ih =>
    simp only [Blocks.instantiate, witLen, witPoly, existsWitLen, existsWitPoly, flatLen, flatPoly,
      blockLen, Slots, rounds, eval_add, eval_mul, eval_C, ih]
    ring

private theorem flatLen_counts (p : Nat) {A : Type} {s : A → List Bool} {k w : A → Nat}
    (hk : Counts s k) (hw : Counts s w) : Counts s (fun a => flatLen p (k a) (w a)) :=
  hk.add (hk.mul ((Counts.constant s 1).add ((Counts.constant s (tagBits p)).add
    ((Counts.constant s (p - 1)).mul hw))))

private theorem evalBlock_writer (p : Nat) {A : Type} {s : A → List Bool} {wLen : A → Nat}
    (hw : Counts s wLen)
    (v : ∀ a, Transcript (wLen a) → Bool)
    (hv : Tests (fun z : Σ a, Transcript (wLen a) => frame (s z.1) (List.ofFn z.2))
      (fun z => v z.1 z.2))
    (g : A → Bool) (hg : Tests s g)
    (bits : ∀ a, Transcript (blockLen p (wLen a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => evalBlock p (wLen a) (v a) (g a) (bits a)) := by
  obtain ⟨htag, hrest⟩ := Writes.blocks (m := fun _ => 1)
    (n := fun a => tagBits p + (p - 1) * wLen a) (Counts.constant s 1) hb
  have hbit : Tests s (fun a => (readPair (bits a)).1 0) :=
    Tests.digit (f := fun a => (readPair (bits a)).1) htag (fun _ => 0) (Counts.constant s 0)
  obtain ⟨htb, hcs⟩ := Writes.blocks (m := fun _ => tagBits p)
    (n := fun a => (p - 1) * wLen a) (Counts.constant s (tagBits p)) hrest
  have hval := binaryValue_counts (Counts.constant s (tagBits p))
    (Counts.constant s (2 ^ tagBits p)) (fun a => (readPair (readPair (bits a)).2).1) htb
  have hlt := hval.lt (Counts.constant s (p - 1))
  have hok := hg.not.or (hval.equal (Counts.constant s 0))
  have hcp := Tests.allBits (Counts.constant s (p - 1))
    (fun a (j : Fin (p - 1)) => v a (readTable (readPair (readPair (bits a)).2).2 j)) (by
      let R := Rows (fun _ : A => p - 1)
      let row := Writes.subrow (m := fun _ : R => p - 1) (hw.row (fun _ => p - 1))
        (bits := fun z : R => (readPair (readPair (bits z.1)).2).2)
        (hcs.row _) (fun z : R => z.2) (Counts.column s _)
      exact tests_pull hv (fun z : R => ⟨z.1, _⟩) (((Writes.input s).row _).pair row))
  have hrlen := (Counts.constant s (tagBits p)).add ((Counts.constant s (p - 1)).mul hw)
  have hzero := (allFalse_tests hrlen (fun a => (readPair (bits a)).2) hrest).and hg.not
  exact hbit.cond ((hlt.and hok).and hcp) hzero

private theorem evalFlat_writer (p : Nat) {A : Type} {s : A → List Bool} {slots wLen : A → Nat}
    (hs : Counts s slots) (hw : Counts s wLen)
    (v : ∀ a, Fin (slots a) → Transcript (wLen a) → Bool)
    (hv : Tests (fun z : Σ a, Fin (slots a) × Transcript (wLen a) =>
      frame (s z.1) (ThresholdEncoding.unary z.2.1.val ++ List.ofFn z.2.2))
      (fun z => v z.1 z.2.1 z.2.2))
    (out : ∀ a, Transcript (slots a) → Bool)
    (hout : Tests (fun z : Σ a, Transcript (slots a) => frame (s z.1) (List.ofFn z.2))
      (fun z => out z.1 z.2))
    (bits : ∀ a, Transcript (flatLen p (slots a) (wLen a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => evalFlat p (slots a) (wLen a) (v a) (out a) (bits a)) := by
  have hbl := (Counts.constant s 1).add
    ((Counts.constant s (tagBits p)).add ((Counts.constant s (p - 1)).mul hw))
  obtain ⟨hgs, hbs⟩ := Writes.blocks (n := fun a => slots a * blockLen p (wLen a)) hs hb
  have ho : Tests s (fun a => out a (readPair (bits a)).1) :=
    tests_pull hout (fun a => ⟨a, (readPair (bits a)).1⟩) ((Writes.input s).pair hgs)
  have hall := Tests.allBits hs (fun a i =>
      evalBlock p (wLen a) (v a i) ((readPair (bits a)).1 i) (readTable (readPair (bits a)).2 i)) (by
    let R := Rows slots
    let Q := Σ r : R, Transcript (wLen r.1)
    let col := Counts.column s slots
    have hv' : Tests (fun z : Q => frame (rowInput s slots z.1) (List.ofFn z.2))
        (fun z => v z.1.1 z.1.2 z.2) := by
      obtain ⟨hr, hw'⟩ := read_frame (w := fun z : Q => rowInput s slots z.1)
        (r := fun z => List.ofFn z.2) (Writes.input _)
      obtain ⟨hi, hsa⟩ := Writes.splitUnary (n := fun z : Q => z.1.2.val) (w := fun z : Q => s z.1.1) hr
      exact tests_pull hv (fun z : Q => ⟨z.1.1, z.1.2, z.2⟩) (hsa.pair (hi.unary.append hw'))
    have hg := Tests.digit (f := fun z : R => (readPair (bits z.1)).1)
      (hgs.row slots) (fun z : R => z.2) col
    have hblk := Writes.subrow (hbl.row slots) (hbs.row slots) (fun z : R => z.2) col
    exact evalBlock_writer p (hw.row slots) (fun z => v z.1 z.2) hv' _ hg _ hblk)
  exact ho.and hall

private theorem hash_zero_iff {n : Nat} (tape : Transcript (batchTapeLen n))
    (copy : Fin 9) (k : Fin (n + 3)) (x : Transcript n) :
    decide (hashValue (decodeBatchTape tape copy k) (assignmentVector x) = 0) =
      decide (∀ r : Fin k.val,
        let rowBits := readTable (m := n + 3) (n := n + 1)
          (readTable (m := n + 3) (n := (n + 3) * (n + 1))
            (readTable (m := 9) (n := (n + 3) * ((n + 3) * (n + 1))) tape copy) k)
          ⟨r.val, r.isLt.trans k.isLt⟩
        let (vec, off) := readPair (m := n) (n := 1) rowBits
        ((∑ i : Fin n, if vec i && x i then 1 else 0) + (off 0).toNat) % 2 = 0) := by
  apply decide_eq_decide.mpr
  rw [funext_iff]
  refine forall_congr' fun r => ?_
  set rowBits := readTable (m := n + 3) (n := n + 1)
    (readTable (m := n + 3) (n := (n + 3) * (n + 1))
      (readTable (m := 9) (n := (n + 3) * ((n + 3) * (n + 1))) tape copy) k)
    ⟨r.val, r.isLt.trans k.isLt⟩
  set vec := (readPair (m := n) (n := 1) rowBits).1
  set off := (readPair (m := n) (n := 1) rowBits).2
  have hcast : hashValue (decodeBatchTape tape copy k) (assignmentVector x) r =
      (((∑ i : Fin n, if vec i && x i then 1 else 0) + (off 0).toNat : Nat) : ZMod 2) := by
    simp only [hashValue, rowValue, decodeBatchTape, decodeRow, assignmentVector,
      Nat.cast_add, Nat.cast_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change fieldBit (vec i) * fieldBit (x i) = _
      cases vec i <;> cases x i <;> rfl
    · change fieldBit (off 0) = ((off 0).toNat : ZMod 2)
      cases off 0 <;> rfl
  rw [hcast, Pi.zero_apply, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem evalNegate_writer (p : Nat) {A : Type} {s : A → List Bool} {wLen : A → Nat}
    (hw : Counts s wLen)
    (v : ∀ a, Transcript (wLen a) → Bool)
    (hv : Tests (fun z : Σ a, Transcript (wLen a) => frame (s z.1) (List.ofFn z.2))
      (fun z => v z.1 z.2))
    (bits : ∀ a, Transcript (flatLen p 1 (wLen a)))
    (hb : Writes s (fun a => List.ofFn (bits a))) :
    Tests s (fun a => evalNegate p (wLen a) (v a) (bits a)) := by
  let Q := Σ a, Fin 1 × Transcript (wLen a)
  let U := Σ _a : A, Transcript 1
  refine evalFlat_writer p (Counts.constant s 1) hw (fun a _ => v a) ?_ (fun _ r => !r 0) ?_ bits hb
  · obtain ⟨ha, hiw⟩ := read_frame (w := fun z : Q => s z.1)
      (r := fun z : Q => ThresholdEncoding.unary z.2.1.val ++ List.ofFn z.2.2) (Writes.input _)
    obtain ⟨_, hw'⟩ := Writes.splitUnary (n := fun z : Q => z.2.1.val) (w := fun z : Q => List.ofFn z.2.2) hiw
    exact tests_pull hv (fun z : Q => ⟨z.1, z.2.2⟩) (ha.pair hw')
  · have hr := (read_frame (w := fun u : U => s u.1) (r := fun u : U => List.ofFn u.2)
      (Writes.input _)).2
    exact (Tests.digit (n := fun _ : U => 1) (f := fun u : U => u.2) hr
      (fun _ => 0) (Counts.constant _ 0)).not

private theorem evalExistsStep_writer (p : Nat) {A : Type} {s : A → List Bool} {m sLen wLen : A → Nat}
    (hm : Counts s m) (hsl : Counts s sLen) (hwl : Counts s wLen)
    (v : ∀ a, Transcript (sLen a) → Transcript (m a) → Transcript (wLen a) → Bool)
    (hv : Tests (fun z : Σ a, Transcript (m a) × Transcript (sLen a) × Transcript (wLen a) =>
      frame (frame (s z.1) (List.ofFn z.2.1)) (frame (List.ofFn z.2.2.1) (List.ofFn z.2.2.2)))
      (fun z => v z.1 z.2.2.1 z.2.1 z.2.2.2))
    (coins : ∀ a, Transcript (2 * rounds (m a) * sLen a + doubleTapeLen (m a)))
    (hc : Writes s (fun a => List.ofFn (coins a)))
    (wit : ∀ a, Transcript (existsWitLen p (m a) (wLen a)))
    (hwit : Writes s (fun a => List.ofFn (wit a))) :
    Tests s (fun a => evalExistsStep p (m a) (sLen a) (wLen a) (v a) (coins a) (wit a)) := by
  have hr : Counts s (fun a => 2 * rounds (m a)) :=
    ((Counts.constant s 16).mul (hm.add (Counts.constant s 4))).same fun _ => by unfold rounds; ring
  obtain ⟨hamp, hdbl⟩ := Writes.blocks (n := fun a => doubleTapeLen (m a)) (hr.mul hsl) hc
  have hflAmpC := flatLen_counts p hr hwl
  have hslotsC : Counts s (fun a => Slots (m a)) :=
    (Counts.constant s 9).mul (hm.add (Counts.constant s 3))
  have hisoW := hm.add hflAmpC
  have hisoC := flatLen_counts p hslotsC hisoW
  let U2 := Σ _a : A, Transcript 2
  have hor2 : Tests (fun u : U2 => frame (s u.1) (List.ofFn u.2)) (fun u => u.2 0 || u.2 1) := by
    have h := (read_frame (w := fun u : U2 => s u.1) (r := fun u : U2 => List.ofFn u.2)
      (Writes.input _)).2
    exact (Tests.digit (n := fun _ : U2 => 2) (f := fun u : U2 => u.2) h
        (fun _ => 0) (Counts.constant _ 0)).or
      (Tests.digit (n := fun _ : U2 => 2) (f := fun u : U2 => u.2) h
        (fun _ => 1) (Counts.constant _ 1))
  let btOf (a : A) (j : Fin 2) : Transcript (batchTapeLen (m a)) :=
    if j.val = 0 then (readPair (m := batchTapeLen (m a)) (readPair (coins a)).2).1
    else (readPair (m := batchTapeLen (m a)) (readPair (coins a)).2).2
  let layer2 (a : A) (j : Fin 2) :=
    evalFlat p (Slots (m a)) (m a + flatLen p (2 * rounds (m a)) (wLen a))
      (evalTensor (m a) _ (evalAmplify p (m a) (sLen a) (wLen a) (v a) (readPair (coins a)).1) (btOf a j))
      (fun ans => (List.ofFn ans).any id)
  refine evalFlat_writer p (Counts.constant s 2) hisoC layer2 ?_ (fun _ r => r 0 || r 1) hor2 wit hwit
  let Z2 := Σ a : A, Fin 2 × Transcript (flatLen p (Slots (m a))
    (m a + flatLen p (2 * rounds (m a)) (wLen a)))
  let sZ2 (u : Z2) := frame (s u.1) (ThresholdEncoding.unary u.2.1.val ++ List.ofFn u.2.2)
  obtain ⟨ha1, hjw⟩ := read_frame (s := sZ2) (w := fun u : Z2 => s u.1)
    (r := fun u : Z2 => ThresholdEncoding.unary u.2.1.val ++ List.ofFn u.2.2) (Writes.input sZ2)
  obtain ⟨hj, hw2⟩ := Writes.splitUnary (n := fun u : Z2 => u.2.1.val)
    (w := fun u : Z2 => List.ofFn u.2.2) hjw
  let US := Σ y : Z2, Transcript (Slots (m y.1))
  have horS : Tests (fun u : US => frame (sZ2 u.1) (List.ofFn u.2))
      (fun u => (List.ofFn u.2).any id) := by
    obtain ⟨hy, ha⟩ := read_frame (w := fun u : US => sZ2 u.1) (r := fun u : US => List.ofFn u.2)
      (Writes.input _)
    have hs := hslotsC.pull (fun u : US => u.1.1) (ha1.pull Sigma.fst hy)
    exact (Tests.some hs (fun u i => u.2 i)
      (Tests.digit (f := fun z : Rows (fun u : US => Slots (m u.1.1)) => z.1.2)
        (ha.row _) (fun z => z.2) (Counts.column _ _))).same
      fun u => Bool.eq_iff_iff.mpr (by
        simp only [List.any_eq_true, List.mem_ofFn, id_eq, decide_eq_true_eq, exists_exists_eq_and])
  refine evalFlat_writer p (hslotsC.pull Sigma.fst ha1) (hisoW.pull Sigma.fst ha1)
    (fun y => evalTensor (m y.1) _
      (evalAmplify p (m y.1) (sLen y.1) (wLen y.1) (v y.1) (readPair (coins y.1)).1) (btOf y.1 y.2.1))
    ?_ (fun _ ans => (List.ofFn ans).any id) horS (fun y => y.2.2) hw2
  let Z3 := Σ y : Z2, Fin (Slots (m y.1)) ×
    Transcript (m y.1 + flatLen p (2 * rounds (m y.1)) (wLen y.1))
  let sZ3 (u : Z3) := frame (sZ2 u.1) (ThresholdEncoding.unary u.2.1.val ++ List.ofFn u.2.2)
  obtain ⟨hy3, hiw3⟩ := read_frame (s := sZ3) (w := fun u : Z3 => sZ2 u.1)
    (r := fun u : Z3 => ThresholdEncoding.unary u.2.1.val ++ List.ofFn u.2.2) (Writes.input sZ3)
  obtain ⟨hi3, hw3⟩ := Writes.splitUnary (n := fun u : Z3 => u.2.1.val)
    (w := fun u : Z3 => List.ofFn u.2.2) hiw3
  have ha3 := ha1.pull Sigma.fst hy3
  have hj3 := hj.pull Sigma.fst hy3
  have hm3 := hm.pull (fun u : Z3 => u.1.1) ha3
  obtain ⟨hx3, haw3⟩ := Writes.blocks
    (n := fun u : Z3 => flatLen p (2 * rounds (m u.1.1)) (wLen u.1.1)) hm3 hw3
  have hm3p3 := hm3.add (Counts.constant sZ3 3)
  have hbtLen : Counts sZ3 (fun u => batchTapeLen (m u.1.1)) :=
    (Counts.constant sZ3 9).mul (hm3p3.mul (hm3p3.mul (hm3.add (Counts.constant sZ3 1))))
  obtain ⟨ht1, ht2⟩ := Writes.blocks (n := fun u : Z3 => batchTapeLen (m u.1.1)) hbtLen (hdbl.pull _ ha3)
  have hbt : Writes sZ3 (fun u => List.ofFn (btOf u.1.1 u.1.2.1)) :=
    (Writes.branch (hj3.equal (Counts.constant sZ3 0)) ht1 ht2).eq fun u => by
      dsimp only [btOf]; by_cases h : u.1.2.1.val = 0 <;> simp [h]
  let ck (u : Z3) : Fin 9 × Fin (m u.1.1 + 3) := (finProdFinEquiv (m := 9) (n := m u.1.1 + 3)).symm u.2.1
  have hcopy : Counts sZ3 (fun u => (ck u).1.val) := Counts.prodLeft (m := fun _ => 9) hi3 hm3p3
  have hk3 : Counts sZ3 (fun u => (ck u).2.val) := Counts.prodRight (m := fun _ => 9) hi3 hm3p3
  have hbyC := Writes.subrow (m := fun _ => 9)
    (hm3p3.mul (hm3p3.mul (hm3.add (Counts.constant sZ3 1))))
    (bits := fun u => btOf u.1.1 u.1.2.1) hbt (fun u => (ck u).1) hcopy
  have hbyK := Writes.subrow (m := fun u => m u.1.1 + 3)
    (hm3p3.mul (hm3.add (Counts.constant sZ3 1)))
    (bits := fun u => readTable (btOf u.1.1 u.1.2.1) (ck u).1) hbyC (fun u => (ck u).2) hk3
  let kVal (u : Z3) := (ck u).2.val
  let rowOf (w : Rows kVal) : Transcript (m w.1.1.1 + 1) :=
    readTable (m := m w.1.1.1 + 3) (n := m w.1.1.1 + 1)
      (readTable (readTable (btOf w.1.1.1 w.1.1.2.1) (ck w.1).1) (ck w.1).2)
      ⟨w.2.val, w.2.isLt.trans (ck w.1).2.isLt⟩
  have hrow : Writes (rowInput sZ3 kVal) (fun w => List.ofFn (rowOf w)) :=
    Writes.subrow ((hm3.add (Counts.constant sZ3 1)).row kVal) (hbyK.row kVal)
      (fun w : Rows kVal => ⟨w.2.val, w.2.isLt.trans (ck w.1).2.isLt⟩) (Counts.column sZ3 kVal)
  obtain ⟨hvec, hoff⟩ := Writes.blocks (n := fun _ => 1) (hm3.row kVal) hrow
  have hrowOk : Tests (rowInput sZ3 kVal) (fun w =>
      decide (((∑ i : Fin (m w.1.1.1),
        if (readPair (rowOf w)).1 i && (readPair w.1.2.2).1 i then 1 else 0) +
        ((readPair (rowOf w)).2 0).toNat) % 2 = 0)) := by
    have hsum := Counts.filter (hm3.row kVal)
      (fun w i => (readPair (rowOf w)).1 i && (readPair w.1.2.2).1 i)
      ((Tests.digit (f := fun t : Rows (fun w : Rows kVal => m w.1.1.1) => (readPair (rowOf t.1)).1)
          (hvec.row _) (fun t => t.2) (Counts.column _ _)).and
       (Tests.digit (f := fun t : Rows (fun w : Rows kVal => m w.1.1.1) => (readPair t.1.1.2.2).1)
          ((hx3.row kVal).row _) (fun t => t.2) (Counts.column _ _)))
    have hob := Tests.digit (f := fun w : Rows kVal => (readPair (rowOf w)).2) hoff
      (fun _ => 0) (Counts.constant _ 0)
    have hot : Counts _ (fun w : Rows kVal => ((readPair (rowOf w)).2 0).toNat) :=
      (hob.weight (Counts.constant _ 1)).same fun w => by cases (readPair (rowOf w)).2 0 <;> rfl
    exact ((hsum.add hot).mod (Counts.constant _ 2)).equal (Counts.constant _ 0)
  have hhash : Tests sZ3 (fun u =>
      decide (hashValue (decodeBatchTape (btOf u.1.1 u.1.2.1) (ck u).1 (ck u).2)
        (assignmentVector (readPair u.2.2).1) = 0)) :=
    (Tests.every hk3 (fun u (r : Fin (kVal u)) =>
        decide (((∑ i : Fin (m u.1.1),
          if (readPair (rowOf ⟨u, r⟩)).1 i && (readPair u.2.2).1 i then 1 else 0) +
          ((readPair (rowOf ⟨u, r⟩)).2 0).toNat) % 2 = 0)) hrowOk).same fun u =>
      (decide_eq_decide.mpr (by simp only [decide_eq_true_eq]; rfl)).trans
        (hash_zero_iff (btOf u.1.1 u.1.2.1) (ck u).1 (ck u).2 (readPair u.2.2).1).symm
  let UM := Σ y : Z3, Transcript (2 * rounds (m y.1.1))
  have hmaj : Tests (fun u : UM => frame (sZ3 u.1) (List.ofFn u.2)) (fun u => majority u.2) := by
    obtain ⟨hy, ha⟩ := read_frame (w := fun u : UM => sZ3 u.1) (r := fun u : UM => List.ofFn u.2)
      (Writes.input _)
    have hrr := hr.pull (fun u : UM => u.1.1.1) (ha3.pull Sigma.fst hy)
    have hhalf : Counts _ (fun u : UM => rounds (m u.1.1.1)) :=
      (Counts.constant _ 8).mul ((hm3.pull Sigma.fst hy).add (Counts.constant _ 4))
    exact hhalf.lt (Counts.filter hrr (fun u i => u.2 i)
      (Tests.digit (f := fun t : Rows (fun u : UM => 2 * rounds (m u.1.1.1)) => t.1.2)
        (ha.row _) (fun t => t.2) (Counts.column _ _)))
  have hampT : Tests sZ3 (fun u =>
      evalAmplify p (m u.1.1) (sLen u.1.1) (wLen u.1.1) (v u.1.1)
        (readPair (coins u.1.1)).1 (readPair u.2.2).1 (readPair u.2.2).2) := by
    refine evalFlat_writer p (hr.pull _ ha3) (hwl.pull _ ha3)
      (fun u k => v u.1.1 (readTable (readPair (coins u.1.1)).1 k) (readPair u.2.2).1)
      ?_ (fun _ => majority) hmaj (fun u => (readPair u.2.2).2) haw3
    let Z4 := Σ u : Z3, Fin (2 * rounds (m u.1.1)) × Transcript (wLen u.1.1)
    obtain ⟨hu4, hkw4⟩ := read_frame (w := fun t : Z4 => sZ3 t.1)
      (r := fun t : Z4 => ThresholdEncoding.unary t.2.1.val ++ List.ofFn t.2.2) (Writes.input _)
    obtain ⟨hk4, hw4⟩ := Writes.splitUnary (n := fun t : Z4 => t.2.1.val)
      (w := fun t : Z4 => List.ofFn t.2.2) hkw4
    have ha4 := ha3.pull Sigma.fst hu4
    have hcoin4 := Writes.subrow (hsl.pull _ ha4) (hamp.pull _ ha4) (fun t : Z4 => t.2.1) hk4
    exact tests_pull hv (fun t : Z4 => ⟨t.1.1.1, (readPair t.1.2.2).1,
      readTable (readPair (coins t.1.1.1)).1 t.2.1, t.2.2⟩)
      ((ha4.pair (hx3.pull Sigma.fst hu4)).pair (hcoin4.pair hw4))
  exact (hhash.cond hampT (Tests.fixed sZ3 false)).same fun u => by simp [evalTensor, ck]

private theorem shift_body_writer {A : Type} {s : A → List Bool} {n : A → Nat}
    (q : Polynomial Nat) (rest : Blocks) (body : A → List Bool → Bool)
    (hbody : Tests (fun z : Σ a, Transcript ((q + rest.inputSize).eval (n a)) =>
      frame (s z.1) (List.ofFn z.2)) (fun z => body z.1 (List.ofFn z.2))) :
    Tests (fun z : Σ a' : (Σ a, Transcript (q.eval (n a))), Transcript (rest.inputSize.eval (n a'.1)) =>
      frame (frame (s z.1.1) (List.ofFn z.1.2)) (List.ofFn z.2))
      (fun z => body z.1.1 (List.ofFn z.1.2 ++ List.ofFn z.2)) := by
  let Z := Σ a' : (Σ a, Transcript (q.eval (n a))), Transcript (rest.inputSize.eval (n a'.1))
  obtain ⟨ha, ht⟩ := read_frame (w := fun z : Z => frame (s z.1.1) (List.ofFn z.1.2))
    (r := fun z : Z => List.ofFn z.2) (Writes.input _)
  obtain ⟨hsa0, hx0⟩ := read_frame (w := fun z : Z => s z.1.1)
    (r := fun z : Z => List.ofFn z.1.2) ha
  have hcast (z : Z) : List.ofFn (castTranscript (eval_add).symm (Fin.append z.1.2 z.2)) =
      List.ofFn z.1.2 ++ List.ofFn z.2 := by
    rw [ofFn_castTranscript, List.ofFn_fin_append]
  exact (tests_pull hbody (fun z : Z => ⟨z.1.1, castTranscript (eval_add).symm (Fin.append z.1.2 z.2)⟩)
    (hsa0.pair ((hx0.append ht).eq fun z => (hcast z).symm))).same fun z => by rw [hcast]

private theorem evalPrefix_writer (p : Nat) (B : Blocks) :
    ∀ {A : Type} {s : A → List Bool} {n : A → Nat},
      Counts s n →
      ∀ (body : A → List Bool → Bool),
      Tests (fun z : Σ a, Transcript (B.inputSize.eval (n a)) =>
        frame (s z.1) (List.ofFn z.2)) (fun z => body z.1 (List.ofFn z.2)) →
      Tests (fun z : Σ a, Transcript (coinLen (B.instantiate (n a))) ×
          Transcript (witLen p (B.instantiate (n a))) =>
        frame (s z.1) (frame (List.ofFn z.2.1) (List.ofFn z.2.2)))
        (fun z => evalPrefix p (B.instantiate (n z.1)) (body z.1) z.2.1 z.2.2) := by
  induction B with
  | done =>
    intro A s n _ body hbody
    let Z := Σ a, Transcript (coinLen (Blocks.done.instantiate (n a))) ×
      Transcript (witLen p (Blocks.done.instantiate (n a)))
    obtain ⟨hsa, _⟩ := read_frame (w := fun z : Z => s z.1)
      (r := fun z : Z => frame (List.ofFn z.2.1) (List.ofFn z.2.2)) (Writes.input _)
    let empty (a : A) : Transcript (Blocks.done.inputSize.eval (n a)) :=
      castTranscript (by simp [Blocks.inputSize]) Fin.elim0
    have hemp (a : A) : List.ofFn (empty a) = [] := by
      simp [empty, ofFn_castTranscript]
    exact (tests_pull hbody (fun z : Z => ⟨z.1, empty z.1⟩)
      (hsa.pair ((Writes.fixed _ []).eq fun z => (hemp z.1).symm))).same
        fun z => by rw [hemp]; rfl
  | existsBits q rest ih =>
    intro A s n hn body hbody
    let A' := Σ a, Transcript (q.eval (n a))
    let sA' (a' : A') := frame (s a'.1) (List.ofFn a'.2)
    have hsa' := (read_frame (s := sA') (w := fun a' : A' => s a'.1)
      (r := fun a' : A' => List.ofFn a'.2) (Writes.input sA')).1
    have hih := ih (hn.pull Sigma.fst hsa') (fun a' tail => body a'.1 (List.ofFn a'.2 ++ tail))
      (shift_body_writer q rest body hbody)
    let Z := Σ a, Transcript (coinLen ((Blocks.existsBits q rest).instantiate (n a))) ×
      Transcript (witLen p ((Blocks.existsBits q rest).instantiate (n a)))
    let sZ (z : Z) := frame (s z.1) (frame (List.ofFn z.2.1) (List.ofFn z.2.2))
    obtain ⟨hsa, hcw⟩ := read_frame (s := sZ) (w := fun z : Z => s z.1)
      (r := fun z : Z => frame (List.ofFn z.2.1) (List.ofFn z.2.2)) (Writes.input sZ)
    obtain ⟨hc, hwit⟩ := read_frame (w := fun z : Z => List.ofFn z.2.1)
      (r := fun z : Z => List.ofFn z.2.2) hcw
    have hnZ := hn.pull Sigma.fst hsa
    let U := Σ z : Z, Transcript (q.eval (n z.1)) ×
      Transcript (coinLen (rest.instantiate (n z.1))) ×
      Transcript (witLen p (rest.instantiate (n z.1)))
    have hvZ' : Tests (fun u : U =>
        frame (frame (sZ u.1) (List.ofFn u.2.1)) (frame (List.ofFn u.2.2.1) (List.ofFn u.2.2.2)))
        (fun u => evalPrefix p (rest.instantiate (n u.1.1))
          (fun tail => body u.1.1 (List.ofFn u.2.1 ++ tail)) u.2.2.1 u.2.2.2) := by
      obtain ⟨hzx, hrc⟩ := read_frame (w := fun u : U => frame (sZ u.1) (List.ofFn u.2.1))
        (r := fun u : U => frame (List.ofFn u.2.2.1) (List.ofFn u.2.2.2)) (Writes.input _)
      obtain ⟨hz, hx⟩ := read_frame (w := fun u : U => sZ u.1) (r := fun u : U => List.ofFn u.2.1) hzx
      exact tests_pull hih (fun u : U => ⟨⟨u.1.1, u.2.1⟩, u.2.2⟩) (((hsa.pull Sigma.fst hz).pair hx).pair hrc)
    exact evalExistsStep_writer p (hnZ.eval q)
      ((hnZ.eval (coinPoly rest)).same fun z => (coinLen_eval rest _).symm)
      ((hnZ.eval (witPoly p rest)).same fun z => (witLen_eval p rest _).symm) _ hvZ'
      (fun z => z.2.1) hc (fun z => z.2.2) hwit
  | forallBits q rest ih =>
    intro A s n hn body hbody
    let A' := Σ a, Transcript (q.eval (n a))
    let sA' (a' : A') := frame (s a'.1) (List.ofFn a'.2)
    have hsa' := (read_frame (s := sA') (w := fun a' : A' => s a'.1)
      (r := fun a' : A' => List.ofFn a'.2) (Writes.input sA')).1
    have hih := ih (hn.pull Sigma.fst hsa') (fun a' tail => body a'.1 (List.ofFn a'.2 ++ tail))
      (shift_body_writer q rest body hbody)
    let Z := Σ a, Transcript (coinLen ((Blocks.forallBits q rest).instantiate (n a))) ×
      Transcript (witLen p ((Blocks.forallBits q rest).instantiate (n a)))
    let sZ (z : Z) := frame (s z.1) (frame (List.ofFn z.2.1) (List.ofFn z.2.2))
    obtain ⟨hsa, hcw⟩ := read_frame (s := sZ) (w := fun z : Z => s z.1)
      (r := fun z : Z => frame (List.ofFn z.2.1) (List.ofFn z.2.2)) (Writes.input sZ)
    obtain ⟨hc, hwit⟩ := read_frame (w := fun z : Z => List.ofFn z.2.1)
      (r := fun z : Z => List.ofFn z.2.2) hcw
    have hnZ := hn.pull Sigma.fst hsa
    have hmZ := hnZ.eval q
    have hwlZ : Counts sZ (fun z => witLen p (rest.instantiate (n z.1))) :=
      (hnZ.eval (witPoly p rest)).same fun z => (witLen_eval p rest _).symm
    have hnegLenZ := flatLen_counts p (Counts.constant sZ 1) hwlZ
    have hrZ : Counts sZ (fun z => 2 * rounds (q.eval (n z.1))) :=
      ((Counts.constant sZ 16).mul (hmZ.add (Counts.constant sZ 4))).same fun _ => by unfold rounds; ring
    have hexLenZ := flatLen_counts p (Counts.constant sZ 2)
      (flatLen_counts p ((Counts.constant sZ 9).mul (hmZ.add (Counts.constant sZ 3)))
        (hmZ.add (flatLen_counts p hrZ hnegLenZ)))
    refine evalNegate_writer p hexLenZ
      (fun z => evalExistsStep p (q.eval (n z.1)) (coinLen (rest.instantiate (n z.1)))
        (flatLen p 1 (witLen p (rest.instantiate (n z.1))))
        (fun s0 x0 w0 => evalNegate p _ (evalPrefix p (rest.instantiate (n z.1))
          (fun tail => body z.1 (List.ofFn x0 ++ tail)) s0) w0) z.2.1)
      ?_ (fun z => z.2.2) hwit
    let W := Σ z : Z, Transcript (existsWitLen p (q.eval (n z.1))
      (flatLen p 1 (witLen p (rest.instantiate (n z.1)))))
    let sW (w : W) := frame (sZ w.1) (List.ofFn w.2)
    obtain ⟨hzW, hwW⟩ := read_frame (s := sW) (w := fun w : W => sZ w.1)
      (r := fun w : W => List.ofFn w.2) (Writes.input sW)
    let U := Σ w : W, Transcript (q.eval (n w.1.1)) ×
      Transcript (coinLen (rest.instantiate (n w.1.1))) ×
      Transcript (flatLen p 1 (witLen p (rest.instantiate (n w.1.1))))
    have hvW : Tests (fun u : U =>
        frame (frame (sW u.1) (List.ofFn u.2.1)) (frame (List.ofFn u.2.2.1) (List.ofFn u.2.2.2)))
        (fun u => evalNegate p (witLen p (rest.instantiate (n u.1.1.1)))
          (evalPrefix p (rest.instantiate (n u.1.1.1))
            (fun tail => body u.1.1.1 (List.ofFn u.2.1 ++ tail)) u.2.2.1) u.2.2.2) := by
      let sU (u : U) := frame (frame (sW u.1) (List.ofFn u.2.1)) (frame (List.ofFn u.2.2.1) (List.ofFn u.2.2.2))
      obtain ⟨hwx, hcwU⟩ := read_frame (s := sU)
        (w := fun u : U => frame (sW u.1) (List.ofFn u.2.1))
        (r := fun u : U => frame (List.ofFn u.2.2.1) (List.ofFn u.2.2.2)) (Writes.input sU)
      obtain ⟨hw0, hx0⟩ := read_frame (w := fun u : U => sW u.1) (r := fun u : U => List.ofFn u.2.1) hwx
      obtain ⟨hc0, hwt0⟩ := read_frame (w := fun u : U => List.ofFn u.2.2.1)
        (r := fun u : U => List.ofFn u.2.2.2) hcwU
      have hz0 := hzW.pull Sigma.fst hw0
      refine evalNegate_writer p (hwlZ.pull _ hz0) _ ?_ (fun u => u.2.2.2) hwt0
      let V := Σ u : U, Transcript (witLen p (rest.instantiate (n u.1.1.1)))
      obtain ⟨hu1, hw1⟩ := read_frame (w := fun t : V => sU t.1) (r := fun t : V => List.ofFn t.2)
        (Writes.input _)
      exact tests_pull hih (fun t : V => ⟨⟨t.1.1.1.1, t.1.2.1⟩, t.1.2.2.1, t.2⟩)
        (((hsa.pull _ (hz0.pull Sigma.fst hu1)).pair (hx0.pull Sigma.fst hu1)).pair
          ((hc0.pull Sigma.fst hu1).pair hw1))
    exact evalExistsStep_writer p (hmZ.pull Sigma.fst hzW)
      (((hnZ.eval (coinPoly rest)).same fun z => (coinLen_eval rest _).symm).pull Sigma.fst hzW)
      (hnegLenZ.pull Sigma.fst hzW) _ hvW (fun w => w.1.2.1) (hc.pull Sigma.fst hzW)
      (fun w => w.2) hwW

/-! ### Running `Description.verifier` as a `BitEmit` test -/

private def plainVerifierMachine (V : Verifier) : Machine where
  base := V.tm
  inputAlphabet := V.input
  outputAlphabet := V.output
  queryStack := V.tm.k₀
  queryAlphabet := V.input
  calls _ := false
  resume _ _ := .halt

private theorem plainVerifier_step (V : Verifier) (O : List Bool → Bool) :
    (plainVerifierMachine V).step O = V.tm.step := by
  funext c; obtain ⟨l, r, s⟩ := c; cases l <;> rfl

private theorem flatAssign_eq_flat (qs : Quantifiers) (a : Assignments qs) :
    flatAssign qs a = List.ofFn (Word.flat qs a) := by
  induction qs with
  | done =>
    apply List.ext_getElem
    · simp only [flatAssign, List.length_nil, Word.order]; rfl
    · intro i h1; cases h1
  | existsBits n rest ih =>
    obtain ⟨x, ys⟩ := a
    apply List.ext_getElem?
    intro i
    rw [flatAssign, ih, List.getElem?_append]
    by_cases hi : i < n
    · have hw : i < (Word.order (existsBits n rest)).width :=
        show i < n + (Word.order rest).width by omega
      simp only [List.length_ofFn, hi, ↓reduceIte, List.getElem?_ofFn, hw, ↓reduceDIte]
      have hf : (finSumFinEquiv (m := n) (n := (Word.order rest).width)).symm ⟨i, hw⟩ =
          Sum.inl ⟨i, hi⟩ := finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      apply congrArg some
      change x ⟨i, hi⟩ = Sum.elim x (rest.valuation ys)
        (((Equiv.refl (Fin n)).sumCongr (Word.order rest).index).symm
          (finSumFinEquiv.symm ⟨i, hw⟩))
      rw [hf]; rfl
    · simp only [List.length_ofFn, hi, ↓reduceIte, List.getElem?_ofFn]
      by_cases hj : i - n < (Word.order rest).width
      · have hw : i < (Word.order (existsBits n rest)).width :=
          show i < n + (Word.order rest).width by omega
        simp only [hj, hw, ↓reduceDIte]
        have hf : (finSumFinEquiv (m := n) (n := (Word.order rest).width)).symm ⟨i, hw⟩ =
            Sum.inr ⟨i - n, hj⟩ := finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp; omega))
        apply congrArg some
        change rest.valuation ys ((Word.order rest).index.symm ⟨i - n, hj⟩) =
          Sum.elim x (rest.valuation ys)
            (((Equiv.refl (Fin n)).sumCongr (Word.order rest).index).symm
              (finSumFinEquiv.symm ⟨i, hw⟩))
        rw [hf]; rfl
      · have hw : ¬i < (Word.order (existsBits n rest)).width :=
          show ¬i < n + (Word.order rest).width by omega
        simp only [hj, hw, ↓reduceDIte]
  | forallBits n rest ih =>
    obtain ⟨x, ys⟩ := a
    apply List.ext_getElem?
    intro i
    rw [flatAssign, ih, List.getElem?_append]
    by_cases hi : i < n
    · have hw : i < (Word.order (forallBits n rest)).width :=
        show i < n + (Word.order rest).width by omega
      simp only [List.length_ofFn, hi, ↓reduceIte, List.getElem?_ofFn, hw, ↓reduceDIte]
      have hf : (finSumFinEquiv (m := n) (n := (Word.order rest).width)).symm ⟨i, hw⟩ =
          Sum.inl ⟨i, hi⟩ := finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      apply congrArg some
      change x ⟨i, hi⟩ = Sum.elim x (rest.valuation ys)
        (((Equiv.refl (Fin n)).sumCongr (Word.order rest).index).symm
          (finSumFinEquiv.symm ⟨i, hw⟩))
      rw [hf]; rfl
    · simp only [List.length_ofFn, hi, ↓reduceIte, List.getElem?_ofFn]
      by_cases hj : i - n < (Word.order rest).width
      · have hw : i < (Word.order (forallBits n rest)).width :=
          show i < n + (Word.order rest).width by omega
        simp only [hj, hw, ↓reduceDIte]
        have hf : (finSumFinEquiv (m := n) (n := (Word.order rest).width)).symm ⟨i, hw⟩ =
            Sum.inr ⟨i - n, hj⟩ := finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp; omega))
        apply congrArg some
        change rest.valuation ys ((Word.order rest).index.symm ⟨i - n, hj⟩) =
          Sum.elim x (rest.valuation ys)
            (((Equiv.refl (Fin n)).sumCongr (Word.order rest).index).symm
              (finSumFinEquiv.symm ⟨i, hw⟩))
        rw [hf]; rfl
      · have hw : ¬i < (Word.order (forallBits n rest)).width :=
          show ¬i < n + (Word.order rest).width by omega
        simp only [hj, hw, ↓reduceDIte]

theorem description_accepts_writer (D : Description) (ht : D.Total) :
    Tests (fun z : Σ w : List Bool, Transcript (D.blocks.inputSize.eval w.length) =>
      frame z.1 (List.ofFn z.2))
      (fun z =>
        let x : Transcript (D.width z.1) := castTranscript (D.blocks.input_eq z.1.length).symm z.2
        @decide (D.verifier.Runs (D.clock.eval z.1.length) (fixedInput z.1) x true)
          (Classical.propDecidable _)) := by
  let Z := Σ w : List Bool, Transcript (D.blocks.inputSize.eval w.length)
  let s (z : Z) := frame z.1 (List.ofFn z.2)
  obtain ⟨hw, hx⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z : Z => List.ofFn z.2)
    (Writes.input s)
  let inp (z : Z) := fixedInput z.1 ++ List.ofFn z.2
  have hinp : Writes s inp := (hw.length.unary.append hw).append hx
  refine BitOracleReplay.Batch.finish_writer (plainVerifierMachine D.verifier) hinp
    (hw.length.eval D.clock) (fun _ _ => false) _ (fun _ _ _ _ => Tests.fixed _ false) fun z => ?_
  let x : Transcript (D.width z.1) := castTranscript (D.blocks.input_eq z.1.length).symm z.2
  obtain ⟨b, finish, ⟨run⟩, halt, out⟩ := ht z.1 x
  have hof : List.ofFn x = List.ofFn z.2 := ofFn_castTranscript _ _
  have hinit : BitOracleReplay.initial (plainVerifierMachine D.verifier) (inp z) =
      D.verifier.start (fixedInput z.1) x := by
    simp [BitOracleReplay.initial, plainVerifierMachine, Verifier.start, inp, hof]; rfl
  have htr : StateTransition.EvalsToInTime ((plainVerifierMachine D.verifier).step (fun _ => false))
      (BitOracleReplay.initial (plainVerifierMachine D.verifier) (inp z)) (some finish)
      (D.clock.eval z.1.length) := by
    rwa [plainVerifier_step, hinit]
  obtain ⟨qs, tr⟩ := TraceWithin.of_run (plainVerifierMachine D.verifier).queryAt ⟨htr⟩
  refine ⟨finish, qs, tr, halt, ?_⟩
  have hrep : BitOracleReplay.report (plainVerifierMachine D.verifier) finish = b := by
    simp [BitOracleReplay.report, plainVerifierMachine, out]; exact D.verifier.output.apply_symm_apply b
  rw [hrep]
  have heq : (D.verifier.Runs (D.clock.eval z.1.length) (fixedInput z.1) x true) ↔ b = true := by
    constructor
    · intro h
      have h1 := D.verifier.circuit_eval _ _ _ _ h
      have h2 := D.verifier.circuit_eval _ _ _ _ ⟨finish, ⟨run⟩, halt, out⟩
      exact h2.symm.trans h1
    · rintro rfl; exact ⟨finish, ⟨run⟩, halt, out⟩
  exact (Bool.eq_iff_iff.mpr ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans heq)).symm

/-! ### Main uniform fixed-prime Toda–Ogiwara and H1 theorems -/

theorem toda_ogiwara_prime_uniform (p : Nat) (hp : p.Prime) {L : List Bool → Prop} (hL : InPH L) :
    RandomQuery.RandomReduction L (modLanguage p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, htot, hdef⟩ := hL
  let cp := coinPoly D.blocks
  let wp := witPoly p D.blocks
  let body (w : List Bool) (bits : List Bool) : Bool :=
    let x : Transcript (D.width w) := fun i => bits[i.val]?.getD false
    @decide (D.verifier.Runs (D.clock.eval w.length) (fixedInput w) x true)
      (Classical.propDecidable _)
  have hbodyW : Tests (fun z : Σ w : List Bool, Transcript (D.blocks.inputSize.eval w.length) =>
      frame z.1 (List.ofFn z.2)) (fun z => body z.1 (List.ofFn z.2)) :=
    (description_accepts_writer D htot).same fun z => by
      dsimp only [body]
      have hxe : (fun i : Fin (D.width z.1) => (List.ofFn z.2)[i.val]?.getD false) =
          castTranscript (D.blocks.input_eq z.1.length).symm z.2 := by
        funext i
        have hi : i.val < D.blocks.inputSize.eval z.1.length := by
          rw [← D.blocks.input_eq]; exact i.isLt
        simp [castTranscript, hi]; rfl
      rw [hxe]
      apply Bool.eq_iff_iff.mpr
      simp only [@decide_eq_true_eq]
      exact Iff.rfl
  have hpref := evalPrefix_writer p D.blocks
    (Writes.input (id : List Bool → List Bool)).length body hbodyW
  let A := Σ w : List Bool, Transcript (cp.eval w.length)
  let sA (a : A) := beforeInput a.1 a.2
  let m (a : A) := wp.eval a.1.length
  obtain ⟨hwA, hcA⟩ := read_frame (s := sA) (w := Sigma.fst) (r := fun a : A => List.ofFn a.2)
    (Writes.input sA)
  have hm : Counts sA m := hwA.length.eval wp
  let Z := Σ a : A, Transcript (m a)
  let pred (a : A) (y : Transcript (m a)) : Bool :=
    evalPrefix p (D.prefixAt a.1) (body a.1)
      (castTranscript (coinLen_eval D.blocks a.1.length).symm a.2)
      (castTranscript (witLen_eval p D.blocks a.1.length).symm y)
  have hpred : Tests (fun z : Z => frame (sA z.1) (List.ofFn z.2)) (fun z => pred z.1 z.2) := by
    obtain ⟨ha, hw⟩ := read_frame (w := fun z : Z => sA z.1) (r := fun z : Z => List.ofFn z.2)
      (Writes.input _)
    obtain ⟨hw0, hc0⟩ := read_frame (w := fun z : Z => z.1.1) (r := fun z : Z => List.ofFn z.1.2) ha
    refine tests_pull hpref (fun z : Z => ⟨z.1.1,
      castTranscript (coinLen_eval D.blocks z.1.1.length).symm z.1.2,
      castTranscript (witLen_eval p D.blocks z.1.1.length).symm z.2⟩) ?_
    exact hw0.pair ((hc0.eq fun z => (ofFn_castTranscript (coinLen_eval D.blocks z.1.1.length).symm z.1.2).symm).pair
      (hw.eq fun z => (ofFn_castTranscript (witLen_eval p D.blocks z.1.1.length).symm z.2).symm))
  obtain ⟨out, ⟨F, hF⟩, _, hcnt⟩ := emit_counting_circuit hm pred hpred
  refine ⟨F, cp, fun w => ?_⟩
  let ⟨eC, heC⟩ := coinEquiv (D.prefixAt w)
  let eCast : Transcript (cp.eval w.length) ≃ Transcript (coinLen (D.prefixAt w)) :=
    Equiv.arrowCongr (finCongr (coinLen_eval D.blocks w.length).symm) (Equiv.refl Bool)
  let e : Transcript (cp.eval w.length) ≃ Seed (D.prefixAt w) × extraCoins (D.prefixAt w) :=
    eCast.trans eC
  have hbodyEq : (fun a => body w (flatAssign (D.prefixAt w) a)) = D.accepts w := by
    funext a
    rw [flatAssign_eq_flat]
    dsimp only [body, Description.accepts]
    have : (fun i : Fin (D.width w) => (List.ofFn (Word.flat (D.prefixAt w) a))[i.val]?.getD false) =
        Word.flat (D.prefixAt w) a := funext fun i => by
      rw [List.getElem?_ofFn, dite_eq_left (show i.val < (Word.order (D.prefixAt w)).width from i.isLt)]
      rfl
    rw [this]
    apply Bool.eq_iff_iff.mpr
    simp only [@decide_eq_true_eq]
    exact Iff.rfl
  have hstep (t : Transcript (cp.eval w.length)) :
      characteristic (modLanguage p) (F.generate (beforeInput w t)) =
        nonzeroMod p (prefixVerifier p (D.prefixAt w) (D.accepts w) (e t).1) := by
    have hft := hF ⟨w, t⟩
    dsimp only [sA] at hft
    rw [hft, characteristic, modLanguage, modCount, hcnt ⟨w, t⟩]
    let ew : Transcript (m ⟨w, t⟩) ≃ Transcript (witLen p (D.prefixAt w)) :=
      Equiv.arrowCongr (finCongr (witLen_eval p D.blocks w.length).symm) (Equiv.refl Bool)
    have hcw : eventCount (Transcript (m ⟨w, t⟩)) (fun y => pred ⟨w, t⟩ y = true) =
        eventCount (Transcript (witLen p (D.prefixAt w)))
          (fun y => evalPrefix p (D.prefixAt w) (body w) (eCast t) y = true) :=
      eventCount_congr_equiv ew fun _ => Iff.rfl
    rw [hcw, evalPrefix_count p, hbodyEq, ← heC (eCast t)]
    apply Bool.eq_iff_iff.mpr
    simp only [e, Equiv.trans_apply, nonzeroMod, decide_eq_true_eq, bne_iff_ne, ne_eq]
  have hcard : Fintype.card (Transcript (cp.eval w.length)) =
      Fintype.card (Seed (D.prefixAt w)) * Fintype.card (extraCoins (D.prefixAt w)) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hcntE : eventCount (Transcript (cp.eval w.length))
      (fun t => characteristic (modLanguage p) (F.generate (beforeInput w t)) ≠ characteristic L w) =
      eventCount (Seed (D.prefixAt w))
        (fun s => nonzeroMod p (prefixVerifier p (D.prefixAt w) (D.accepts w) s) ≠ characteristic L w) *
      Fintype.card (extraCoins (D.prefixAt w)) := by
    simp_rw [hstep]
    rw [eventCount_congr_equiv e
      (Q := fun q => nonzeroMod p (prefixVerifier p (D.prefixAt w) (D.accepts w) q.1) ≠
        characteristic L w ∧ True) (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩),
      eventCount_prod_and (fun s => nonzeroMod p (prefixVerifier p (D.prefixAt w) (D.accepts w) s) ≠
        characteristic L w) (fun _ => True)]
    simp [eventCount]
  rw [hcntE, hcard, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [← hdef w]; exact randomized_mod_prefix p _ _)

theorem random_reduction_postcompose {L O₁ O₂ : List Bool → Prop}
    (h : RandomQuery.RandomReduction L O₁) (G : Generator) (hG : ∀ w, O₁ w ↔ O₂ (G.generate w)) :
    RandomQuery.RandomReduction L O₂ := by
  obtain ⟨F, coins, herr⟩ := h
  obtain ⟨H, hH⟩ := (Writes.from_function ⟨F, rfl⟩ id).map ⟨G, rfl⟩
  refine ⟨H, coins, fun w => ?_⟩
  have heq (t : Transcript (coins.eval w.length)) :
      characteristic O₂ (H.generate (beforeInput w t)) =
        characteristic O₁ (F.generate (beforeInput w t)) := by
    have := hH (beforeInput w t)
    dsimp only [id_eq] at this
    rw [this, characteristic, characteristic]
    exact decide_eq_decide.mpr (hG _).symm
  simp_rw [heq]
  exact herr w

theorem toda_ogiwara_fixed_mod_uniform (q₀ : Nat) (hq : 2 ≤ q₀) {L : List Bool → Prop} (hL : InPH L) :
    RandomQuery.RandomReduction L (modLanguage q₀) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
  obtain ⟨G, hG⟩ := mod_divisor_reduction (by omega) hp.pos hd
  exact random_reduction_postcompose (toda_ogiwara_prime_uniform p hp hL) G hG

theorem fixed_mod_shift_batch (p : Nat) (hp : p.Prime) {L : List Bool → Prop} (hL : InPH L) :
    ∃ B : ShiftBatch, B.Clocked ∧ B.Both (modLanguage p) L :=
  ShiftBatch.of_random (toda_ogiwara_prime_uniform p hp hL)

theorem fixed_mod_ph_to_batch {q₀ : Nat} (hq : 2 ≤ q₀) (h : InBPPNPBatch (modLanguage q₀))
    {L : List Bool → Prop} (hL : InPH L) : InBPPNPBatch L :=
  batch_np_iff_sat.mpr (RandomQuery.batch_closed L (modLanguage q₀)
    (toda_ogiwara_fixed_mod_uniform q₀ hq hL) (batch_np_iff_sat.mp h))

theorem fixed_mod_in_ph_batch (q₀ : Nat) (hq : 2 ≤ q₀) (h : InBPPNPBatch (modLanguage q₀)) :
    InPH = InBPPNPBatch ∧ InBPPNPBatch = InBPPNP ∧ InBPPNP = InSigmaThree ∧ InSigmaThree = InPiThree := by
  have h1 : InPH = InBPPNPBatch := funext fun L => propext
    ⟨fixed_mod_ph_to_batch hq h, fun hL => sat_bpp_in_ph (bpp_np_iff_sat.mp (batch_upper hL))⟩
  have h2 : InBPPNPBatch = InBPPNP := funext fun L => propext
    ⟨batch_upper, fun hL => (congrFun h1 L).mp (sat_bpp_in_ph (bpp_np_iff_sat.mp hL))⟩
  have h3 : InBPPNP = InSigmaThree := funext fun L => propext
    ⟨fun hL => (randomized_upper hL).1,
     fun hL => (congrFun h2 L).mp ((congrFun h1 L).mp (three_in_ph hL))⟩
  have h4 : InSigmaThree = InPiThree := funext fun L => propext
    ⟨fun hL => (randomized_upper ((congrFun h3 L).mpr hL)).2,
     fun hL => (congrFun h3 L).mp ((congrFun h2 L).mp ((congrFun h1 L).mp (three_in_ph hL)))⟩
  exact ⟨h1, h2, h3, h4⟩

end NPOracle.FixedModUniform
