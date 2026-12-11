import Theoretical.Games.GameComplexityG4Model
import Theoretical.Games.GameComplexityEval
import Theoretical.Games.GameComplexityG3Compile
import Theoretical.Games.GameComplexityG2
import Theoretical.Games.GameComplexityNTM
import Theoretical.Machines.BitOracle.BitTableSearch

/-! Proofs for G4: `MIN-RANK-HIGH` is `NEXP₂`-complete (both general and last-bit),
`MIN-RANK-LOW` is `coNEXP₂`-complete, and transfer of G2's arbitrary polynomial-factor
`NEXP₂`-hard gap, non-approximability, bidirectional short NP certificate barrier,
and `NSUBEXP₂` separator barrier to optimal certified rank `μ(F, g)` (§16, G.5). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding _root_.NPOracle.ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier
open BitEmit NondeterministicTime Polynomial TodaExistential.Timed

/-! ### 1. `MinRankInstance` validation and `NEXP₂` membership -/

private theorem decodeLocalCircuits_some_iff (base k : Nat) (ws : List (List Bool)) :
    (decodeLocalCircuits base k ws).isSome ↔
      ws.length = k ∧ ∀ i : Fin ws.length, ∃ C : BooleanCircuit (base + i.val),
        readCircuit (base + i.val) ws[i.val] = some (C, []) := by
  induction k generalizing base ws with
  | zero =>
    cases ws with
    | nil => simp [decodeLocalCircuits]
    | cons _ _ => simp [decodeLocalCircuits]
  | succ k ih =>
    cases ws with
    | nil => simp [decodeLocalCircuits]
    | cons w ws =>
      simp only [decodeLocalCircuits, bind, List.length_cons, Nat.add_right_cancel_iff]
      cases hrc : readCircuit (base + 0) w with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro _ hall; obtain ⟨C, hC⟩ := hall ⟨0, Nat.zero_lt_succ _⟩
        simp only [Nat.add_zero, List.getElem_cons_zero] at hC
        simp only [Nat.add_zero] at hrc; rw [hrc] at hC; cases hC
      | some p =>
        rcases p with ⟨hd, tail⟩
        cases tail with
        | cons _ _ =>
          simp only [Option.bind_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none, false_iff, not_and]
          intro _ hall; obtain ⟨C, hC⟩ := hall ⟨0, Nat.zero_lt_succ _⟩
          simp only [List.getElem_cons_zero] at hC
          rw [hrc] at hC; cases hC
        | nil =>
          simp only [Option.bind_some, List.isEmpty_nil, ↓reduceIte]
          have hmap : ∀ {α β : Type} (o : Option α) (f : α → β),
              (o.bind fun a => pure (f a)).isSome = o.isSome := fun o f => by cases o <;> rfl
          rw [hmap, ih (base + 1) ws]
          constructor
          · rintro ⟨hlen, htl⟩
            refine ⟨hlen, fun i => ?_⟩
            refine Fin.cases ?_ (fun j => ?_) i
            · exact ⟨hd, hrc⟩
            · obtain ⟨C, hC⟩ := htl j
              have hrcCast : ∀ (a b : Nat) (e : a = b) (D : BooleanCircuit a),
                  readCircuit a ws[j.val] = some (D, []) →
                  readCircuit b ws[j.val] = some (cast (congrArg BooleanCircuit e) D, []) := by
                rintro a _ rfl D h; exact h
              exact ⟨cast (congrArg BooleanCircuit (by simp; omega)) C, hrcCast _ _ (by simp; omega) C hC⟩
          · rintro ⟨hlen, hall⟩
            refine ⟨hlen, fun j => ?_⟩
            obtain ⟨C, hC⟩ := hall j.succ
            have hrcCast : ∀ (a b : Nat) (e : a = b) (D : BooleanCircuit a),
                readCircuit a ws[j.val] = some (D, []) →
                readCircuit b ws[j.val] = some (cast (congrArg BooleanCircuit e) D, []) := by
              rintro a _ rfl D h; exact h
            exact ⟨cast (congrArg BooleanCircuit (by simp; omega)) C, hrcCast _ _ (by simp; omega) C hC⟩

private theorem readCircuit_eq_encode {n : Nat} {bits : List Bool} {C : BooleanCircuit n}
    (h : readCircuit n bits = some (C, [])) : bits = encodeCircuit C := by
  have := readCircuit_prefix h
  simpa using this

private theorem encodeCircuit_cast' {n m : Nat} (h : n = m) (C : BooleanCircuit n) :
    encodeCircuit (cast (congrArg BooleanCircuit h) C) = encodeCircuit C := by
  subst h; rfl

private theorem decodeLocalCircuits_get {base k : Nat} {ws : List (List Bool)}
    {fs : (i : Fin k) → BooleanCircuit (base + i.val)}
    (h : decodeLocalCircuits base k ws = some fs) :
    ∃ hlen : ws.length = k, ∀ i : Fin k, ws[i.val]'(by omega) = encodeCircuit (fs i) := by
  induction k generalizing base ws with
  | zero =>
    cases ws with
    | nil => exact ⟨rfl, fun i => i.elim0⟩
    | cons _ _ => simp [decodeLocalCircuits] at h
  | succ k ih =>
    cases ws with
    | nil => simp [decodeLocalCircuits] at h
    | cons w ws =>
      simp only [decodeLocalCircuits, bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨hd, tail, hrc, hif⟩ := h
      cases tail with
      | cons _ _ => simp at hif
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hif
        obtain ⟨tl, htl, rfl⟩ := hif
        obtain ⟨hlen, hget⟩ := ih htl
        refine ⟨by simp [hlen], fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact readCircuit_eq_encode hrc
        · have hj := hget j
          simp only [Fin.val_succ, List.getElem_cons_succ]
          have he : base + 1 + j.val = base + j.succ.val := by simp; omega
          rw [hj]; exact (encodeCircuit_cast' he (tl j)).symm

private def allSigns (q : Nat) : Signs q := ⟨fun _ _ => true, fun _ _ => true⟩

private theorem allSigns_relativeValid {q : Nat} (F : System q) :
    RelativeValid (allSigns q).graph F := by
  intro i x y _ _ hle hfx
  have heq : history x i = history y i := funext fun j =>
    Bool.eq_iff_iff.mpr ⟨(hle j).1 (by simp [allSigns, Signs.graph]),
      (hle j).2 (by simp [allSigns, Signs.graph])⟩
  rwa [← heq]

/-- Extract the `j`-th entry of a serialized `table xs` list (empty if out of range). -/
def tableAt : List Bool → Nat → List Bool
  | bs, 0 => frameHead bs
  | bs, j + 1 => tableAt (frameTail bs) j

private theorem tableAt_ofFn {k : Nat} (xs : Fin k → List Bool) (j : Fin k) :
    tableAt (table (List.ofFn xs)) j.val = xs j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [List.ofFn_succ, table_cons]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [tableAt, frameHead, frame, leadingOnes, first_ones, List.drop_left' (unary_length _)]
    · simp only [Fin.val_succ, tableAt]
      have hft : frameTail (frame (xs 0) (table (List.ofFn fun i : Fin k => xs i.succ))) =
          table (List.ofFn fun i : Fin k => xs i.succ) := by
        simp [frameTail, frame, leadingOnes, first_ones, List.append_assoc,
          ← List.drop_drop, List.drop_left' (unary_length _)]
      rw [hft]; exact ih (fun i => xs i.succ) i

private def localLERaw (q : Nat) (signBits : List Bool) (i : Nat) (x y : List Bool) : Bool :=
  (List.finRange i).all fun j =>
    let p := signBits[i * q + j.val]?.getD false
    let n := signBits[q * q + (i * q + j.val)]?.getD false
    let xv := x[j.val]?.getD false
    let yv := y[j.val]?.getD false
    (!p || !xv || yv) && (!n || !yv || xv)

private def compatRaw (q : Nat) (signBits x y : List Bool) : Bool :=
  (List.finRange q).all fun i =>
    !(x[i.val]?.getD false) || !localLERaw q signBits i.val x y || (y[i.val]?.getD false)

private theorem localLERaw_iff {q : Nat} (H : Signs q) (i : Fin q) (x y : Transcript q) :
    localLERaw q (encodeSigns H) i.val (List.ofFn x) (List.ofFn y) = true ↔
      LocalLE H.graph i (history x i) (history y i) := by
  unfold localLERaw LocalLE Signs.graph history
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine forall_congr' fun j => ?_
  have hjq : j.val < q := j.isLt.trans i.isLt
  have hp : (encodeSigns H)[i.val * q + j.val]?.getD false = H.positive i j := by
    have hlen : (encodeSign H.positive).length = q * q := by simp [encodeSign, encodeTable]
    have hlt : i.val * q + j.val < q * q := by nlinarith [i.isLt, hjq]
    rw [encodeSigns, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [encodeSign, encodeTable, List.getElem_ofFn, finProdFinEquiv, Equiv.coe_fn_symm_mk]
    have hq : 0 < q := by omega
    have hd : (i.val * q + j.val) / q = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hjq, Nat.zero_add]
    have hm : (i.val * q + j.val) % q = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
    simp only [Fin.divNat, Fin.modNat, hd, hm, j.isLt, ↓reduceDIte]
    have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
        H.positive a u1 = H.positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
    have hc' : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
        H.negative a u1 = H.negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
    exact hc _ i (Fin.ext hd) _ _ rfl
  have hn : (encodeSigns H)[q * q + (i.val * q + j.val)]?.getD false = H.negative i j := by
    have hlen1 : (encodeSign H.positive).length = q * q := by simp [encodeSign, encodeTable]
    have hlen2 : (encodeSign H.negative).length = q * q := by simp [encodeSign, encodeTable]
    have hlt : i.val * q + j.val < q * q := by nlinarith [i.isLt, hjq]
    rw [encodeSigns, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [encodeSign, encodeTable, List.getElem_ofFn, finProdFinEquiv, Equiv.coe_fn_symm_mk]
    have hq : 0 < q := by omega
    have hd : (i.val * q + j.val) / q = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hjq, Nat.zero_add]
    have hm : (i.val * q + j.val) % q = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
    simp only [Fin.divNat, Fin.modNat, hd, hm, j.isLt, ↓reduceDIte]
    have hc : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
        H.positive a u1 = H.positive b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
    have hc' : ∀ (a b : Fin q) (e : a = b) (u1 : Fin a.val) (u2 : Fin b.val), u1.val = u2.val →
        H.negative a u1 = H.negative b u2 := by intro a b e u1 u2 eu; subst e; rw [Fin.ext eu]
    first | exact hc _ i (Fin.ext hd) _ _ rfl | exact hc' _ i (Fin.ext hd) _ _ rfl
  rw [hp, hn]
  simp only [List.getElem?_eq_getElem (show j.val < (List.ofFn x).length by simp [hjq]),
    List.getElem?_eq_getElem (show j.val < (List.ofFn y).length by simp [hjq]),
    List.getElem_ofFn, Option.getD_some]
  cases H.positive i j <;> cases H.negative i j <;> cases x ⟨j.val, hjq⟩ <;> cases y ⟨j.val, hjq⟩ <;> decide

private theorem compatRaw_iff {q : Nat} (H : Signs q) (x y : Transcript q) :
    compatRaw q (encodeSigns H) (List.ofFn x) (List.ofFn y) = true ↔ Compatible H.graph x y := by
  unfold compatRaw Compatible
  simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true']
  refine forall_congr' fun i => ?_
  rw [show (List.ofFn x)[i.val]?.getD false = x i by simp,
    show (List.ofFn y)[i.val]?.getD false = y i by simp,
    show localLERaw q (encodeSigns H) i.val (List.ofFn x) (List.ofFn y) = false ↔
      ¬ LocalLE H.graph i (history x i) (history y i) by rw [← localLERaw_iff]; cases localLERaw q _ _ _ _ <;> simp]
  cases x i <;> cases y i <;> tauto

private def certBeforeRaw (locTable : List Bool) (limit : Nat) (x : List Bool) : Bool :=
  (List.finRange limit).all fun t =>
    !(x[t.val]?.getD false) || evalCircuitBit t.val (tableAt locTable t.val) (x.take t.val)

private theorem same_certs_completion {n : Nat} {H : SignedDAG n} {F : System n}
    (hRV : RelativeValid H F) : SameCertificates F (Completion H F) :=
  fun x => agreement_preserves_prefixes (completion_agrees hRV) x n

private theorem certBeforeRaw_iff (I : MinRankInstance) (limit : Nat) (hlim : limit ≤ I.queries)
    (x : Transcript I.queries) :
    certBeforeRaw (table (List.ofFn fun i => encodeCircuit (I.localCircuit i))) limit (List.ofFn x) = true ↔
      CertifiedBefore I.system x limit := by
  unfold certBeforeRaw CertifiedBefore MinRankInstance.system
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi hxi
    have ht := h ⟨i.val, hi⟩
    simp only [tableAt_ofFn _ i, show (List.ofFn x)[i.val]?.getD false = x i by simp, hxi,
      Bool.true_eq_false, false_or] at ht
    have htk : (List.ofFn x).take i.val = List.ofFn (history x i) := by
      apply List.ext_getElem (by simp [i.isLt.le]); intro j _ _; simp [history]
    rwa [htk, evalCircuitBit_eq] at ht
  · intro h t
    have htq : t.val < I.queries := t.isLt.trans_le hlim
    let i : Fin I.queries := ⟨t.val, htq⟩
    simp only [show (List.ofFn x)[t.val]?.getD false = x i by simp [i, htq],
      show tableAt (table (List.ofFn fun j => encodeCircuit (I.localCircuit j))) t.val = encodeCircuit (I.localCircuit i) from tableAt_ofFn _ i]
    have htk : (List.ofFn x).take t.val = List.ofFn (history x i) := by
      apply List.ext_getElem (by simp [htq.le, i]); intro j _ _; simp [history, i]
    rw [htk]
    change x i = false ∨ evalCircuitBit i.val (encodeCircuit (I.localCircuit i)) (List.ofFn (history x i)) = true
    rw [evalCircuitBit_eq]
    cases hxi : x i <;> simp [h i t.isLt, hxi]

private def lowBitsVal (q : Nat) (bits : List Bool) : Nat :=
  let padded := List.replicate q false ++ bits
  let tail := padded.drop (padded.length - q)
  binaryValue (fun j : Fin q => tail[j.val]?.getD false)

private theorem readNat_replicate_false (m : Nat) (bs : List Bool) :
    readNat (List.replicate m false ++ bs) = readNat bs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 0 + readNat (List.replicate m false ++ bs) = readNat bs
    omega

private theorem readNat_drop_of_lt (q : Nat) (bs : List Bool) (h : readNat bs < 2 ^ q) :
    readNat (bs.drop (bs.length - q)) = readNat bs := by
  induction bs with
  | nil => rw [List.drop_nil]
  | cons b bs ih =>
    by_cases hle : bs.length + 1 ≤ q
    · simp [Nat.sub_eq_zero_of_le hle]
    · have hcons : readNat (b :: bs) = (if b then 2 ^ bs.length else 0) + readNat bs := rfl
      cases b with
      | true =>
        have hpow : 2 ^ q ≤ 2 ^ bs.length := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [↓reduceIte] at hcons; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hcons
        rw [List.length_cons, show bs.length + 1 - q = (bs.length - q) + 1 by omega,
          List.drop_succ_cons, hcons]
        exact ih (by omega)

private theorem readNat_ofFn {n : Nat} (v : Transcript n) :
    readNat (List.ofFn v) = binaryValue v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, binaryValue]
    change (if v 0 then 2 ^ (List.ofFn fun i : Fin n => v i.succ).length else 0) +
      readNat (List.ofFn fun i : Fin n => v i.succ) = _
    rw [List.length_ofFn, ih (fun i => v i.succ)]

private theorem lowBitsVal_eq_readNat (q : Nat) (bits : List Bool) (h : readNat bits < 2 ^ q) :
    lowBitsVal q bits = readNat bits := by
  unfold lowBitsVal
  set padded := List.replicate q false ++ bits
  have hlen : padded.length = q + bits.length := by simp [padded]
  have htlen : (padded.drop (padded.length - q)).length = q := by simp [hlen]
  have hof : padded.drop (padded.length - q) =
      List.ofFn (fun j : Fin q => (padded.drop (padded.length - q))[j.val]?.getD false) := by
    apply List.ext_getElem (by simp [htlen]); intro i hi _
    simp only [List.getElem_drop, List.getElem_ofFn, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [← readNat_ofFn, ← hof, readNat_drop_of_lt q padded (by rwa [readNat_replicate_false]),
    readNat_replicate_false]

private theorem lowBitsVal_of_len_le (q : Nat) (bits : List Bool) (hl : bits.length ≤ q) :
    lowBitsVal q bits = readNat bits :=
  lowBitsVal_eq_readNat q bits <|
    (binary_bound bits.get).trans_le (Nat.pow_le_pow_right (by decide) hl)

private theorem flatMap_slice {α : Type} {n stride : Nat} (f : Fin n → List α)
    (hf : ∀ i, (f i).length = stride) (j : Fin n) :
    (((List.finRange n).flatMap f).drop (j.val * stride)).take stride = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [List.take_left' (hf 0)]
    · simp only [Fin.val_succ, Nat.succ_mul, Nat.add_comm _ stride, ← List.drop_drop,
        List.drop_left' (hf 0)]
      exact ih (fun t => f t.succ) (fun t => hf t.succ) i

private theorem two_pow_le_iff_lt_clog (e L : Nat) :
    2 ^ e ≤ L ↔ e < Nat.clog 2 (L + 1) := by
  rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega

private theorem binaryValue_ones (m : Nat) :
    binaryValue (fun _ : Fin m => true) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [binaryValue]; simp only [↓reduceIte, ih, pow_succ']
    have := Nat.two_pow_pos m; omega

private theorem encodeNat_pow_sub_one (m : Nat) (hm : 1 ≤ m) :
    encodeNat (2 ^ m - 1) = List.replicate m true := by
  have hsz : (2 ^ m - 1).size = m := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (by have := Nat.two_pow_pos m; omega)
    · by_contra hlt
      have hle : (2 ^ m - 1).size ≤ m - 1 := by omega
      have h1 : 2 ^ m - 1 < 2 ^ (m - 1) := Nat.size_le.mp hle
      have h2 := Nat.two_pow_pos (m - 1)
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      omega
  unfold encodeNat; rw [hsz, ← binaryValue_ones m, encode_binaryValue]
  apply List.ext_getElem (by simp); intro i _ _; simp

private theorem encodeSigns_get_eq {q : Nat} (bs : Transcript (2 * q * q)) (i : Fin q) (j : Fin i.val) :
    let S : Signs q := ⟨fun a b => bs ⟨a.val * q + b.val, by nlinarith [a.isLt, b.isLt]⟩,
      fun a b => bs ⟨q * q + (a.val * q + b.val), by nlinarith [a.isLt, b.isLt]⟩⟩
    (encodeSigns S)[i.val * q + j.val]?.getD false = (List.ofFn bs)[i.val * q + j.val]?.getD false ∧
    (encodeSigns S)[q * q + (i.val * q + j.val)]?.getD false = (List.ofFn bs)[q * q + (i.val * q + j.val)]?.getD false := by
  intro S
  have hjq : j.val < q := j.isLt.trans i.isLt
  have hlt : i.val * q + j.val < q * q := by nlinarith [i.isLt, hjq]
  have hq : 0 < q := by omega
  have hd : (i.val * q + j.val) / q = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hjq, Nat.zero_add]
  have hm : (i.val * q + j.val) % q = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
  have hlen1 : (encodeSign S.positive).length = q * q := by simp [encodeSign, encodeTable]
  have hlen2 : (encodeSign S.negative).length = q * q := by simp [encodeSign, encodeTable]
  have h1 : i.val * q + j.val < 2 * q * q := by nlinarith
  have h2 : q * q + (i.val * q + j.val) < 2 * q * q := by nlinarith
  have hsymm : finProdFinEquiv.symm (⟨i.val * q + j.val, hlt⟩ : Fin (q * q)) = (i, ⟨j.val, hjq⟩) := by
    apply Prod.ext <;> apply Fin.ext <;> simp [finProdFinEquiv, hd, hm]
  constructor
  · rw [encodeSigns, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, List.getElem?_eq_getElem (by simp; exact h1), Option.getD_some, List.getElem_ofFn]
    simp only [encodeSign, encodeTable, List.getElem_ofFn, hsymm, j.isLt, ↓reduceDIte, S]
  · rw [encodeSigns, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem?_eq_getElem (by simp; exact h2), Option.getD_some, List.getElem_ofFn]
    simp only [encodeSign, encodeTable, List.getElem_ofFn, hsymm, j.isLt, ↓reduceDIte, S]

/-- Total Boolean verifier for a parsed `MinRankInstance` with threshold `k` (given flat witness `w`). -/
private def checkMinRankValid (q k : Nat) (locTable outBits w : List Bool) : Bool :=
  let numG := 2 ^ (2 * q * q)
  let twoQ := 2 ^ q
  if k = 0 then true
  else if !decide (k < twoQ) then false
  else
    let stride := 1 + max (3 * q) ((k + 1) * q)
    decide (numG * stride ≤ w.length) &&
    (List.finRange numG).all fun g =>
      let signBits := List.ofFn (binaryTranscript (2 * q * q) g.val)
      let entry := (w.drop (g.val * stride)).take stride
      let flag := entry[0]?.getD false
      let body := entry.drop 1
      if !flag then
        let i := lowBitsVal q (body.take q)
        let x := (body.drop q).take q
        let y := (body.drop (2 * q)).take q
        decide (i < q) &&
        certBeforeRaw locTable i x &&
        certBeforeRaw locTable i y &&
        localLERaw q signBits i x y &&
        evalCircuitBit i (tableAt locTable i) (x.take i) &&
        !(evalCircuitBit i (tableAt locTable i) (y.take i))
      else
        let vec (a : Nat) := (body.drop (a * q)).take q
        ((List.finRange q).all fun t => !((vec 0)[t.val]?.getD false)) &&
        ((List.finRange k).all fun j =>
          evalCircuitBit q outBits (vec j.val) != evalCircuitBit q outBits (vec (j.val + 1))) &&
        ((List.finRange (k + 1)).all fun a =>
          certBeforeRaw locTable q (vec a.val) &&
          ((List.finRange (k + 1)).all fun b =>
            !decide (a.val < b.val) || compatRaw q signBits (vec a.val) (vec b.val)))

private theorem signs_of_bits (q : Nat) (bs : Transcript (2 * q * q)) :
    let H : Signs q := ⟨fun i j => bs ⟨i.val * q + j.val, by nlinarith [i.isLt, j.isLt]⟩,
      fun i j => bs ⟨q * q + (i.val * q + j.val), by nlinarith [i.isLt, j.isLt]⟩⟩
    ∀ (i : Fin q) (j : Fin i.val),
      (List.ofFn bs)[i.val * q + j.val]?.getD false = H.positive i j ∧
      (List.ofFn bs)[q * q + (i.val * q + j.val)]?.getD false = H.negative i j := fun i j => by
  have h1 : i.val * q + j.val < 2 * q * q := by nlinarith [i.isLt, j.isLt]
  have h2 : q * q + (i.val * q + j.val) < 2 * q * q := by nlinarith [i.isLt, j.isLt]
  simp [h1, h2]

private theorem signs_to_bits {q : Nat} (H : Signs q) :
    ∃ g : Fin (2 ^ (2 * q * q)),
      List.ofFn (binaryTranscript (2 * q * q) g.val) = encodeSigns H := by
  have hlen : (encodeSigns H).length = 2 * q * q := by simp [encodeSigns, encodeSign, encodeTable]; ring
  let v : Transcript (2 * q * q) := fun t => (encodeSigns H)[t.val]'(by omega)
  refine ⟨⟨binaryValue v, binary_bound v⟩, ?_⟩
  rw [encode_binaryValue]
  apply List.ext_getElem (by simp [hlen]); intro i _ _; simp [v]

private theorem signedDAG_to_signs {q : Nat} (H : SignedDAG q) :
    ∃ S : Signs q, S.graph = H := by
  classical
  refine ⟨⟨fun i j => decide (H.pos i j), fun i j => decide (H.neg i j)⟩, ?_⟩
  cases H; simp [Signs.graph]

private theorem checkMinRankValid_spec (I : MinRankInstance) (k : Nat) :
    let locT := table (List.ofFn fun i => encodeCircuit (I.localCircuit i))
    let outB := encodeCircuit I.outputCircuit
    (MinRankAtLeast I k → ∃ w : List Bool,
      w.length ≤ 2 ^ (2 * I.queries * I.queries + 2 * I.queries + 3) ∧
      checkMinRankValid I.queries k locT outB w = true) ∧
    (∀ w : List Bool, checkMinRankValid I.queries k locT outB w = true → MinRankAtLeast I k) := by
  classical
  intro locT outB
  set q := I.queries
  have hlt_bound : MinRankAtLeast I k → k < 2 ^ q := fun hk =>
    rank_bound completion_respects (hk (allSigns q).graph (allSigns_relativeValid I.system))
  constructor
  · intro hk
    by_cases hk0 : k = 0
    · exact ⟨[], Nat.zero_le _, by simp [checkMinRankValid, hk0]⟩
    · have hklt : k < 2 ^ q := hlt_bound hk
      let stride := 1 + max (3 * q) ((k + 1) * q)
      have hexEntry : ∀ g : Fin (2 ^ (2 * q * q)), ∃ entry : List Bool, entry.length = stride ∧
          (let signBits := List.ofFn (binaryTranscript (2 * q * q) g.val)
           let flag := entry[0]?.getD false; let body := entry.drop 1
           if !flag then
             let i := lowBitsVal q (body.take q); let x := (body.drop q).take q; let y := (body.drop (2 * q)).take q
             decide (i < q) && certBeforeRaw locT i x && certBeforeRaw locT i y &&
             localLERaw q signBits i x y && evalCircuitBit i (tableAt locT i) (x.take i) &&
             !(evalCircuitBit i (tableAt locT i) (y.take i))
           else
             let vec (a : Nat) := (body.drop (a * q)).take q
             ((List.finRange q).all fun t => !((vec 0)[t.val]?.getD false)) &&
             ((List.finRange k).all fun j => evalCircuitBit q outB (vec j.val) != evalCircuitBit q outB (vec (j.val + 1))) &&
             ((List.finRange (k + 1)).all fun a => certBeforeRaw locT q (vec a.val) &&
               ((List.finRange (k + 1)).all fun b => !decide (a.val < b.val) || compatRaw q signBits (vec a.val) (vec b.val)))) = true := by
        intro g
        let bs := binaryTranscript (2 * q * q) g.val
        let S : Signs q := ⟨fun i j => bs ⟨i.val * q + j.val, by nlinarith [i.isLt, j.isLt]⟩,
          fun i j => bs ⟨q * q + (i.val * q + j.val), by nlinarith [i.isLt, j.isLt]⟩⟩
        have hlocEq : ∀ (i : Fin q) (x y : Transcript q),
            localLERaw q (List.ofFn bs) i.val (List.ofFn x) (List.ofFn y) =
              localLERaw q (encodeSigns S) i.val (List.ofFn x) (List.ofFn y) := fun i x y => by
          unfold localLERaw
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, List.mem_finRange, true_imp_iff]
          refine forall_congr' fun j => ?_
          obtain ⟨hp, hn⟩ := encodeSigns_get_eq bs i j
          rw [← hp, ← hn]
        by_cases hRV : RelativeValid S.graph I.system
        · obtain ⟨v, hv0, halt, hchain, hcert⟩ :=
            (rank_certificate S.graph I.outputCircuit.eval (Completion S.graph I.system) completion_respects k).mp (hk S.graph hRV)
          let raw := (List.finRange (k + 1)).flatMap fun a => List.ofFn (v a)
          have hrawL : raw.length = (k + 1) * q := by simp [raw, List.length_flatMap, Nat.mul_comm]
          let body := raw ++ List.replicate (max (3 * q) ((k + 1) * q) - raw.length) false
          have hvec : ∀ a : Fin (k + 1), (body.drop (a.val * q)).take q = List.ofFn (v a) := fun a => by
            have hle : a.val * q ≤ raw.length := by rw [hrawL]; exact Nat.mul_le_mul_right q a.isLt.le
            have hle2 : q ≤ (raw.drop (a.val * q)).length := by
              rw [List.length_drop, hrawL]
              have h1 : (a.val + 1) * q ≤ (k + 1) * q := Nat.mul_le_mul_right q a.isLt
              have h2 : (a.val + 1) * q = a.val * q + q := Nat.succ_mul a.val q
              omega
            simp only [body, List.drop_append_of_le_length hle, List.take_append_of_le_length hle2]
            exact flatMap_slice (fun t : Fin (k + 1) => List.ofFn (v t)) (fun _ => by simp) a
          refine ⟨true :: body, by dsimp only [stride, body]; rw [List.length_cons, List.length_append, hrawL, List.length_replicate]; omega, ?_⟩
          simp only [List.getElem?_cons_zero, Option.getD_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.drop_succ_cons, List.drop_zero, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
            true_imp_iff, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, bne_iff_ne]
          refine ⟨⟨fun t => ?_, fun j => ?_⟩, fun a => ⟨?_, fun b => ?_⟩⟩
          · rw [show (0 : Nat) = (0 : Fin (k + 1)).val from rfl, hvec 0, hv0]; simp [zeroTranscript]
          · rw [show j.val + 1 = j.succ.val from rfl, show j.val = j.castSucc.val from rfl,
              hvec j.castSucc, hvec j.succ, evalCircuitBit_eq, evalCircuitBit_eq]
            exact halt j
          · rw [hvec a]
            exact (certBeforeRaw_iff I q le_rfl (v a)).mpr ((same_certs_completion hRV (v a)).mpr (hcert a))
          · by_cases hab : a.val < b.val
            · right; rw [hvec a, hvec b]
              refine (compatRaw_iff S (v a) (v b)).mpr (hchain a b hab) |>.symm.trans ?_ |>.symm
              unfold compatRaw; apply Bool.eq_iff_iff.mpr
              simp only [List.all_eq_true, List.mem_finRange, true_imp_iff]
              refine forall_congr' fun t => ?_; rw [hlocEq t (v a) (v b)]
            · exact Or.inl hab
        · unfold RelativeValid at hRV; push Not at hRV
          obtain ⟨i, x, y, hcx, hcy, hle, hfx, hfy⟩ := hRV
          let raw := List.ofFn (binaryTranscript q i.val) ++ List.ofFn x ++ List.ofFn y
          have hrawL : raw.length = 3 * q := by simp [raw]; omega
          let body := raw ++ List.replicate (max (3 * q) ((k + 1) * q) - raw.length) false
          have hbi : body.take q = List.ofFn (binaryTranscript q i.val) := by
            simp [body, raw, List.append_assoc, List.take_left' (by simp : (List.ofFn (binaryTranscript q i.val)).length = q)]
          have hbx : (body.drop q).take q = List.ofFn x := by
            simp [body, raw, List.append_assoc, List.drop_left' (by simp : (List.ofFn (binaryTranscript q i.val)).length = q),
              List.take_left' (by simp : (List.ofFn x).length = q)]
          have hby : (body.drop (2 * q)).take q = List.ofFn y := by
            rw [show 2 * q = q + q by omega, ← List.drop_drop]
            simp [body, raw, List.append_assoc, List.drop_left' (by simp : (List.ofFn (binaryTranscript q i.val)).length = q),
              List.drop_left' (by simp : (List.ofFn x).length = q),
              List.take_left' (by simp : (List.ofFn y).length = q)]
          have hi_val : lowBitsVal q (List.ofFn (binaryTranscript q i.val)) = i.val := by
            rw [lowBitsVal_of_len_le q _ (by simp), readNat_ofFn, binaryValue_encode,
              Nat.mod_eq_of_lt (i.isLt.trans Nat.lt_two_pow_self)]
          have htk : ∀ z : Transcript q, (List.ofFn z).take i.val = List.ofFn (history z i) := fun z => by
            apply List.ext_getElem (by simp [i.isLt.le]); intro j _ _; simp [history]
          refine ⟨false :: body, by dsimp only [stride, body]; rw [List.length_cons, List.length_append, hrawL, List.length_replicate]; omega, ?_⟩
          simp only [List.getElem?_cons_zero, Option.getD_some, Bool.not_false, ↓reduceIte,
            List.drop_succ_cons, List.drop_zero, hbi, hbx, hby, hi_val, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true']
          refine ⟨⟨⟨⟨⟨i.isLt, (certBeforeRaw_iff I i.val i.isLt.le x).mpr hcx⟩,
            (certBeforeRaw_iff I i.val i.isLt.le y).mpr hcy⟩,
            by rw [hlocEq i x y]; exact (localLERaw_iff S i x y).mpr hle⟩,
            by rw [tableAt_ofFn _ i, htk x, evalCircuitBit_eq]; exact hfx⟩,
            by rw [tableAt_ofFn _ i, htk y, evalCircuitBit_eq]; exact Bool.eq_false_iff.mpr hfy⟩
      choose ent hentL hentOk using hexEntry
      let w := (List.finRange (2 ^ (2 * q * q))).flatMap ent
      have hwL : w.length = 2 ^ (2 * q * q) * stride := by
        simp [w, List.length_flatMap, hentL, Nat.mul_comm]
      have hstr : stride ≤ 2 ^ (2 * q + 3) := by
        have hqlt : q < 2 ^ q := Nat.lt_two_pow_self
        have h2q : 2 ^ (2 * q) = 2 ^ q * 2 ^ q := by rw [two_mul, pow_add]
        have hpow3 : 2 ^ (2 * q + 3) = 8 * 2 ^ (2 * q) := by rw [pow_add, mul_comm]; rfl
        have hmul1 : (k + 1) * q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hklt hqlt.le
        have hmul2 : 1 ≤ 2 ^ q := Nat.two_pow_pos q
        have hmul3 : 2 ^ q ≤ 2 ^ (2 * q) := by rw [h2q]; exact Nat.le_mul_of_pos_left _ hmul2
        dsimp only [stride]; omega
      refine ⟨w, ?_, ?_⟩
      · rw [hwL, show 2 * q * q + 2 * q + 3 = 2 * q * q + (2 * q + 3) by omega, pow_add]
        exact Nat.mul_le_mul_left _ hstr
      · unfold checkMinRankValid
        simp only [hk0, ↓reduceIte, hklt, decide_true, Bool.not_true, Bool.false_eq_true,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_imp_iff]
        refine ⟨hwL.ge, fun g => ?_⟩
        have hsl : (w.drop (g.val * (1 + max (3 * q) ((k + 1) * q)))).take (1 + max (3 * q) ((k + 1) * q)) = ent g :=
          flatMap_slice ent hentL g
        have hok := hentOk g
        dsimp only at hok ⊢
        rw [hsl]; exact hok
  · intro w hw H hRV
    obtain ⟨S, rfl⟩ := signedDAG_to_signs H
    by_cases hk0 : k = 0
    · subst hk0
      exact (rank_certificate S.graph I.outputCircuit.eval (Completion S.graph I.system) completion_respects 0).mpr
        ⟨fun _ => zeroTranscript q, rfl, fun j => j.elim0, fun _ _ h => by omega, fun _ i _ h => by simp [zeroTranscript] at h⟩
    · unfold checkMinRankValid at hw
      simp only [hk0, ↓reduceIte] at hw
      by_cases hklt : k < 2 ^ q
      · simp only [hklt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_imp_iff] at hw
        obtain ⟨g, hg⟩ := signs_to_bits S
        have hchk := hw.2 g
        rw [hg] at hchk
        set entry := (w.drop (g.val * (1 + max (3 * q) ((k + 1) * q)))).take (1 + max (3 * q) ((k + 1) * q))
        set body := entry.drop 1
        have hstL : entry.length = 1 + max (3 * q) ((k + 1) * q) := by
          have : (g.val + 1) * (1 + max (3 * q) ((k + 1) * q)) ≤ w.length :=
            (Nat.mul_le_mul_right _ g.isLt).trans hw.1
          have h2 : (g.val + 1) * (1 + max (3 * q) ((k + 1) * q)) =
              g.val * (1 + max (3 * q) ((k + 1) * q)) + (1 + max (3 * q) ((k + 1) * q)) := Nat.succ_mul ..
          simp only [entry, List.length_take, List.length_drop]; omega
        have hbdL : max (3 * q) ((k + 1) * q) ≤ body.length := by simp [body, hstL]
        cases hfl : entry[0]?.getD false with
        | false =>
          simp only [hfl, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
          obtain ⟨⟨⟨⟨⟨hi, hcx⟩, hcy⟩, hle⟩, hfx⟩, hfy⟩ := hchk
          let idx : Fin q := ⟨lowBitsVal q (body.take q), hi⟩
          have hxL : ((body.drop q).take q).length = q := by simp; omega
          have hyL : ((body.drop (2 * q)).take q).length = q := by simp; omega
          let x : Transcript q := fun t => ((body.drop q).take q)[t.val]'(by omega)
          let y : Transcript q := fun t => ((body.drop (2 * q)).take q)[t.val]'(by omega)
          have hxo : (body.drop q).take q = List.ofFn x := by apply List.ext_getElem (by simp [hxL]); intro j _ _; simp [x]
          have hyo : (body.drop (2 * q)).take q = List.ofFn y := by apply List.ext_getElem (by simp [hyL]); intro j _ _; simp [y]
          rw [hxo] at hcx hle hfx; rw [hyo] at hcy hle hfy
          have htk : ∀ z : Transcript q, (List.ofFn z).take idx.val = List.ofFn (history z idx) := fun z => by
            apply List.ext_getElem (by simp [idx.isLt.le]); intro j _ _; simp [history]
          rw [tableAt_ofFn _ idx, htk x, evalCircuitBit_eq] at hfx
          rw [tableAt_ofFn _ idx, htk y, evalCircuitBit_eq] at hfy
          have hbad := hRV idx x y ((certBeforeRaw_iff I idx.val idx.isLt.le x).mp hcx)
            ((certBeforeRaw_iff I idx.val idx.isLt.le y).mp hcy)
            ((localLERaw_iff S idx x y).mp hle) hfx
          exact Bool.noConfusion (hbad.symm.trans hfy)
        | true =>
          simp only [hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.not_eq_true',
            bne_iff_ne, Bool.or_eq_true, decide_eq_false_iff_not] at hchk
          obtain ⟨⟨hz0, halt⟩, hca⟩ := hchk
          have hvL : ∀ a : Fin (k + 1), ((body.drop (a.val * q)).take q).length = q := fun a => by
            have : (a.val + 1) * q ≤ (k + 1) * q := Nat.mul_le_mul_right q a.isLt
            have h2 : (a.val + 1) * q = a.val * q + q := Nat.succ_mul a.val q
            simp only [List.length_take, List.length_drop]; omega
          let v : Fin (k + 1) → Transcript q := fun a t => ((body.drop (a.val * q)).take q)[t.val]'(by rw [hvL a]; exact t.isLt)
          have hvo : ∀ a : Fin (k + 1), (body.drop (a.val * q)).take q = List.ofFn (v a) := fun a => by
            apply List.ext_getElem (by simp [hvL a]); intro j _ _; simp [v]
          rw [rank_certificate S.graph I.outputCircuit.eval (Completion S.graph I.system) completion_respects k]
          refine ⟨v, funext fun t => ?_, fun j => ?_, fun a b hab => ?_, fun a => ?_⟩
          · have h0 := hz0 t; rw [show (0 : Nat) = (0 : Fin (k + 1)).val from rfl, hvo 0] at h0
            simpa [zeroTranscript] using h0
          · have hj := halt j
            rw [show j.val + 1 = j.succ.val from rfl, show j.val = j.castSucc.val from rfl,
              hvo j.castSucc, hvo j.succ, evalCircuitBit_eq, evalCircuitBit_eq] at hj
            exact hj
          · rcases (hca a).2 b with hna | hc
            · exact (hna hab).elim
            · rw [hvo a, hvo b] at hc; exact (compatRaw_iff S (v a) (v b)).mp hc
          · have hcc := (hca a).1; rw [hvo a] at hcc
            exact (same_certs_completion hRV (v a)).mp ((certBeforeRaw_iff I q le_rfl (v a)).mp hcc)
      · simp [hklt] at hw

private theorem count_cond {A : Type} {s : A → List Bool} {p : A → Bool} {m n : A → Nat}
    (hp : Tests s p) (hm : Counts s m) (hn : Counts s n) :
    Counts s fun a => if p a then m a else n a :=
  (Writes.branch hp hm hn).eq fun a => by cases h : p a <;> simp [h]

private theorem count_max {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n) :
    Counts s fun a => max (m a) (n a) :=
  (count_cond (hm.le hn) hn hm).same fun a => by
    by_cases h : m a ≤ n a <;> simp [h]; omega

private theorem tableAt_eq_iterate (bs : List Bool) (j : Nat) :
    tableAt bs j = frameHead (frameTail^[j] bs) := by
  induction j generalizing bs with
  | zero => rfl
  | succ j ih => simp [tableAt, Function.iterate_succ_apply, ih]

private theorem frameTail_writes {A : Type} {s : A → List Bool} {bs : A → List Bool}
    (hbs : Writes s bs) : Writes s fun a => frameTail (bs a) :=
  hbs.drop ((hbs.ones.add (Counts.constant s 1)).add hbs.ones)

private theorem frameHead_writes {A : Type} {s : A → List Bool} {bs : A → List Bool}
    (hbs : Writes s bs) : Writes s fun a => frameHead (bs a) :=
  (hbs.drop (hbs.ones.add (Counts.constant s 1))).take hbs.ones

private theorem validFrame_tests {A : Type} {s : A → List Bool} {bs : A → List Bool}
    (hbs : Writes s bs) : Tests s fun a => validFrame (bs a) :=
  ((hbs.ones.add (Counts.constant s 1)).add hbs.ones).le hbs.length

private theorem tableAt_writes {A : Type} {s : A → List Bool} {bs : A → List Bool} {j : A → Nat}
    (hbs : Writes s bs) (hj : Counts s j) : Writes s fun a => tableAt (bs a) (j a) := by
  have hftC : Computes frameTail := (frameTail_writes (Writes.input id)).computes
  let v (a : A) (t : Nat) := frameTail^[t] (bs a)
  have hiter := Writes.iterate hj v hbs
    ((Writes.input (fun z : Rows j => v z.1 z.2.val)).map hftC |>.eq fun z =>
      (Function.iterate_succ_apply' frameTail z.2.val _).symm)
    (fun a i _ => by
      rw [show v a (i + 1) = frameTail (v a i) from Function.iterate_succ_apply' ..]
      exact (List.length_drop).le.trans (Nat.sub_le _ _))
  exact (frameHead_writes hiter).eq fun a => (tableAt_eq_iterate (bs a) (j a)).symm

private theorem lowBitsVal_writes {A : Type} {s : A → List Bool} {q : A → Nat} {bits : A → List Bool}
    (hq : Counts s q) (h2q : Counts s fun a => 2 ^ q a) (hb : Writes s bits) :
    Counts s fun a => lowBitsVal (q a) (bits a) := by
  have hpad := (count_replicate hq false).append hb
  have htail := hpad.drop (hpad.length.sub hq)
  let rq := hq.row q
  let col := Counts.column s q
  have hbit := (htail.row q).bit col
  have hexp := (rq.sub (Counts.constant _ 1)).sub col
  have hpw := hexp.binaryPower (h2q.row q) fun z => Nat.pow_le_pow_right (by decide) (by omega)
  exact (Counts.sum hq
      (fun a j => if ((List.replicate (q a) false ++ bits a).drop ((List.replicate (q a) false ++ bits a).length - q a))[j.val]?.getD false
        then 2 ^ (q a - 1 - j.val) else 0)
      (hbit.weight hpw)).same fun a => by
    unfold lowBitsVal; rw [binaryValue_eq_sum]

private theorem tests_all {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (p : ∀ a, Fin (n a) → Bool)
    (hp : Tests (rowInput s n) fun z => p z.1 z.2) :
    Tests s fun a => (List.finRange (n a)).all (p a) :=
  (Tests.every hn p hp).same fun a =>
    Bool.eq_iff_iff.mpr <| by simp [List.all_eq_true]

private theorem localLERaw_tests {A : Type} {s : A → List Bool} {q i : A → Nat}
    {sb x y : A → List Bool}
    (hq : Counts s q) (hi : Counts s i) (hsb : Writes s sb) (hx : Writes s x) (hy : Writes s y) :
    Tests s fun a => localLERaw (q a) (sb a) (i a) (x a) (y a) := by
  let col := Counts.column s i
  let rq := hq.row i; let ri := hi.row i
  let rsb := hsb.row i; let rx := hx.row i; let ry := hy.row i
  have slot := (ri.mul rq).add col
  have hp := rsb.bit slot
  have hn := rsb.bit ((rq.mul rq).add slot)
  have hxv := rx.bit col
  have hyv := ry.bit col
  exact tests_all hi (fun a j =>
    (!((sb a)[i a * q a + j.val]?.getD false) || !((x a)[j.val]?.getD false) || ((y a)[j.val]?.getD false)) &&
    (!((sb a)[q a * q a + (i a * q a + j.val)]?.getD false) || !((y a)[j.val]?.getD false) || ((x a)[j.val]?.getD false)))
    (((hp.not.or hxv.not).or hyv).and ((hn.not.or hyv.not).or hxv))

private theorem compatRaw_tests {A : Type} {s : A → List Bool} {q : A → Nat}
    {sb x y : A → List Bool}
    (hq : Counts s q) (hsb : Writes s sb) (hx : Writes s x) (hy : Writes s y) :
    Tests s fun a => compatRaw (q a) (sb a) (x a) (y a) := by
  let col := Counts.column s q
  let rx := hx.row q; let ry := hy.row q
  exact tests_all hq (fun a i =>
    !((x a)[i.val]?.getD false) || !localLERaw (q a) (sb a) i.val (x a) (y a) || ((y a)[i.val]?.getD false))
    (((rx.bit col).not.or (localLERaw_tests (hq.row q) col (hsb.row q) rx ry).not).or (ry.bit col))

private theorem certBeforeRaw_tests {A : Type} {s : A → List Bool} {loc x : A → List Bool}
    {lim : A → Nat} (hloc : Writes s loc) (hlim : Counts s lim) (hx : Writes s x) :
    Tests s fun a => certBeforeRaw (loc a) (lim a) (x a) := by
  let col := Counts.column s lim
  let rx := hx.row lim
  exact tests_all hlim (fun a t =>
    !((x a)[t.val]?.getD false) || evalCircuitBit t.val (tableAt (loc a) t.val) ((x a).take t.val))
    ((rx.bit col).not.or (evalCircuitBit_tests col (tableAt_writes (hloc.row lim) col) (rx.take col)))

private theorem checkMinRankValid_tests {A : Type} {s : A → List Bool}
    {q k : A → Nat} {loc out w : A → List Bool}
    (hq : Counts s q) (hk : Counts s k) (hloc : Writes s loc) (hout : Writes s out) (hw : Writes s w) :
    Tests s fun a => checkMinRankValid (q a) (k a) (loc a) (out a) (w a) := by
  have hk0 := hk.equal (Counts.constant s 0)
  have h2q2 := ((Counts.constant s 2).mul hq).mul hq
  let fits (a : A) : Bool := decide (2 * q a * q a < Nat.clog 2 ((w a).length + 1))
  have hfits : Tests s fits := h2q2.lt (hw.length.add (Counts.constant s 1)).clog
  have hcap := hw.length.add (Counts.constant s 1)
  have heG := count_cond hfits h2q2 (Counts.constant s 0)
  have heQ := count_cond hfits hq (Counts.constant s 0)
  have hnumG := heG.binaryPower hcap fun a => by
    dsimp only [fits]; by_cases h : 2 * q a * q a < Nat.clog 2 ((w a).length + 1)
    · simp only [h, decide_true, ↓reduceIte]; exact ((two_pow_le_iff_lt_clog _ _).mpr h).trans (Nat.le_succ _)
    · simp [h]
  have htwoQ := heQ.binaryPower hcap fun a => by
    dsimp only [fits]; by_cases h : 2 * q a * q a < Nat.clog 2 ((w a).length + 1)
    · simp only [h, decide_true, ↓reduceIte]
      have hle : q a ≤ 2 * q a * q a := by rw [Nat.mul_assoc]; nlinarith
      exact (Nat.pow_le_pow_right (by decide) hle).trans (((two_pow_le_iff_lt_clog _ _).mpr h).trans (Nat.le_succ _))
    · simp [h]
  let stride (a : A) := 1 + max (3 * q a) ((k a + 1) * q a)
  have hstride : Counts s stride :=
    (Counts.constant s 1).add (count_max ((Counts.constant s 3).mul hq) ((hk.add (Counts.constant s 1)).mul hq))
  let numG (a : A) := 2 ^ (if fits a then 2 * q a * q a else 0)
  have hperG : Tests (rowInput s numG) fun z =>
      let a := z.1
      let signBits := List.ofFn (binaryTranscript (if fits a then 2 * q a * q a else 0) z.2.val)
      let entry := ((w a).drop (z.2.val * stride a)).take (stride a)
      let flag := entry[0]?.getD false
      let body := entry.drop 1
      if !flag then
        let i := lowBitsVal (if fits a then q a else 0) (body.take (q a))
        let x := (body.drop (q a)).take (q a)
        let y := (body.drop (2 * q a)).take (q a)
        decide (i < q a) &&
        certBeforeRaw (loc a) i x &&
        certBeforeRaw (loc a) i y &&
        localLERaw (q a) signBits i x y &&
        evalCircuitBit i (tableAt (loc a) i) (x.take i) &&
        !(evalCircuitBit i (tableAt (loc a) i) (y.take i))
      else
        let vec (t : Nat) := (body.drop (t * q a)).take (q a)
        ((List.finRange (q a)).all fun t => !((vec 0)[t.val]?.getD false)) &&
        ((List.finRange (k a)).all fun j =>
          evalCircuitBit (q a) (out a) (vec j.val) != evalCircuitBit (q a) (out a) (vec (j.val + 1))) &&
        ((List.finRange (k a + 1)).all fun u =>
          certBeforeRaw (loc a) (q a) (vec u.val) &&
          ((List.finRange (k a + 1)).all fun v =>
            !decide (u.val < v.val) || compatRaw (q a) signBits (vec u.val) (vec v.val))) := by
    let rq := hq.row numG; let rk := hk.row numG; let rloc := hloc.row numG
    let rout := hout.row numG; let rw_ := hw.row numG; let rstr := hstride.row numG
    let reG := heG.row numG; let rnumG := hnumG.row numG; let reQ := heQ.row numG; let rtwoQ := htwoQ.row numG
    let rg := Counts.column s numG
    have hsb := Writes.binary reG rnumG rg
    have hentry := (rw_.drop (rg.mul rstr)).take rstr
    have hflag := hentry.bit (Counts.constant _ 0)
    have hbody := hentry.drop (Counts.constant _ 1)
    have hi := lowBitsVal_writes reQ rtwoQ (hbody.take rq)
    have hx := (hbody.drop rq).take rq
    have hy := (hbody.drop ((Counts.constant _ 2).mul rq)).take rq
    have hfalse := (((((hi.lt rq).and (certBeforeRaw_tests rloc hi hx)).and
      (certBeforeRaw_tests rloc hi hy)).and (localLERaw_tests rq hi hsb hx hy)).and
      (evalCircuitBit_tests hi (tableAt_writes rloc hi) (hx.take hi))).and
      (evalCircuitBit_tests hi (tableAt_writes rloc hi) (hy.take hi)).not
    have hv0 := (hbody.drop ((Counts.constant _ 0).mul rq)).take rq
    have hz0 := tests_all rq (fun z t => !((((((w z.1).drop (z.2.val * stride z.1)).take (stride z.1)).drop 1).drop (0 * q z.1)).take (q z.1))[t.val]?.getD false)
      ((hv0.row (fun z => q z.1)).bit (Counts.column (rowInput s numG) (fun z => q z.1))).not
    have halt : Tests (rowInput s numG) (fun z => (List.finRange (k z.1)).all fun j =>
        let body := (((w z.1).drop (z.2.val * stride z.1)).take (stride z.1)).drop 1
        evalCircuitBit (q z.1) (out z.1) ((body.drop (j.val * q z.1)).take (q z.1)) !=
          evalCircuitBit (q z.1) (out z.1) ((body.drop ((j.val + 1) * q z.1)).take (q z.1))) := by
      let fk := fun z : Rows numG => k z.1
      let col := Counts.column (rowInput s numG) fk
      let b := hbody.row fk; let q' := rq.row fk; let o' := rout.row fk
      let v1 := (b.drop (col.mul q')).take q'
      let v2 := (b.drop ((col.add (Counts.constant _ 1)).mul q')).take q'
      exact tests_all rk (fun z j =>
          let body := (((w z.1).drop (z.2.val * stride z.1)).take (stride z.1)).drop 1
          evalCircuitBit (q z.1) (out z.1) ((body.drop (j.val * q z.1)).take (q z.1)) !=
            evalCircuitBit (q z.1) (out z.1) ((body.drop ((j.val + 1) * q z.1)).take (q z.1)))
        ((evalCircuitBit_tests q' o' v1).xor (evalCircuitBit_tests q' o' v2) |>.same fun _ =>
          (by decide : ∀ a b : Bool, (a ^^ b) = (a != b)) _ _)
    have hchain : Tests (rowInput s numG) (fun z => (List.finRange (k z.1 + 1)).all fun u =>
        let signBits := List.ofFn (binaryTranscript (if fits z.1 then 2 * q z.1 * q z.1 else 0) z.2.val)
        let body := (((w z.1).drop (z.2.val * stride z.1)).take (stride z.1)).drop 1
        certBeforeRaw (loc z.1) (q z.1) ((body.drop (u.val * q z.1)).take (q z.1)) &&
        ((List.finRange (k z.1 + 1)).all fun v =>
          !decide (u.val < v.val) || compatRaw (q z.1) signBits
            ((body.drop (u.val * q z.1)).take (q z.1)) ((body.drop (v.val * q z.1)).take (q z.1)))) := by
      let fk1 := fun z : Rows numG => k z.1 + 1
      let rk1 := rk.add (Counts.constant _ 1)
      let cu := Counts.column (rowInput s numG) fk1
      let b1 := hbody.row fk1; let q1 := rq.row fk1; let l1 := rloc.row fk1; let sb1 := hsb.row fk1
      let vu := (b1.drop (cu.mul q1)).take q1
      let fk1' := fun y : Rows fk1 => k y.1.1 + 1
      let cv := Counts.column (rowInput (rowInput s numG) fk1) fk1'
      let b2 := b1.row fk1'; let q2 := q1.row fk1'
      let vv := (b2.drop (cv.mul q2)).take q2
      have hinner := tests_all (rk1.row fk1) (fun y v =>
          let signBits := List.ofFn (binaryTranscript (if fits y.1.1 then 2 * q y.1.1 * q y.1.1 else 0) y.1.2.val)
          let body := (((w y.1.1).drop (y.1.2.val * stride y.1.1)).take (stride y.1.1)).drop 1
          !decide (y.2.val < v.val) || compatRaw (q y.1.1) signBits
            ((body.drop (y.2.val * q y.1.1)).take (q y.1.1)) ((body.drop (v.val * q y.1.1)).take (q y.1.1)))
        (((cu.row fk1').lt cv).not.or (compatRaw_tests q2 (sb1.row fk1') (vu.row fk1') vv))
      exact tests_all rk1 (fun z u =>
          let signBits := List.ofFn (binaryTranscript (if fits z.1 then 2 * q z.1 * q z.1 else 0) z.2.val)
          let body := (((w z.1).drop (z.2.val * stride z.1)).take (stride z.1)).drop 1
          certBeforeRaw (loc z.1) (q z.1) ((body.drop (u.val * q z.1)).take (q z.1)) &&
          ((List.finRange (k z.1 + 1)).all fun v =>
            !decide (u.val < v.val) || compatRaw (q z.1) signBits
              ((body.drop (u.val * q z.1)).take (q z.1)) ((body.drop (v.val * q z.1)).take (q z.1))))
        ((certBeforeRaw_tests l1 q1 vu).and hinner)
    exact hflag.not.cond hfalse ((hz0.and halt).and hchain)
  have hall := tests_all hnumG (fun a g =>
      let signBits := List.ofFn (binaryTranscript (if fits a then 2 * q a * q a else 0) g.val)
      let entry := ((w a).drop (g.val * stride a)).take (stride a)
      let flag := entry[0]?.getD false
      let body := entry.drop 1
      if !flag then
        let i := lowBitsVal (if fits a then q a else 0) (body.take (q a))
        let x := (body.drop (q a)).take (q a)
        let y := (body.drop (2 * q a)).take (q a)
        decide (i < q a) &&
        certBeforeRaw (loc a) i x &&
        certBeforeRaw (loc a) i y &&
        localLERaw (q a) signBits i x y &&
        evalCircuitBit i (tableAt (loc a) i) (x.take i) &&
        !(evalCircuitBit i (tableAt (loc a) i) (y.take i))
      else
        let vec (t : Nat) := (body.drop (t * q a)).take (q a)
        ((List.finRange (q a)).all fun t => !((vec 0)[t.val]?.getD false)) &&
        ((List.finRange (k a)).all fun j =>
          evalCircuitBit (q a) (out a) (vec j.val) != evalCircuitBit (q a) (out a) (vec (j.val + 1))) &&
        ((List.finRange (k a + 1)).all fun u =>
          certBeforeRaw (loc a) (q a) (vec u.val) &&
          ((List.finRange (k a + 1)).all fun v =>
            !decide (u.val < v.val) || compatRaw (q a) signBits (vec u.val) (vec v.val)))) hperG
  exact (hk0.cond (Tests.fixed s true)
    (hfits.and ((hk.lt htwoQ).and (((hnumG.mul hstride).le hw.length).and hall)))).same fun a => by
    unfold checkMinRankValid
    by_cases h0 : k a = 0
    · simp [h0]
    · simp only [h0, decide_false, ↓reduceIte]
      by_cases hf : 2 * q a * q a < Nat.clog 2 ((w a).length + 1)
      · have hfe : fits a = true := decide_eq_true hf
        let rowOk (eq1 eq2 g : Nat) : Bool :=
          let signBits := List.ofFn (binaryTranscript eq2 g)
          let entry := ((w a).drop (g * stride a)).take (stride a)
          let flag := entry[0]?.getD false; let body := entry.drop 1
          if !flag then
            let i := lowBitsVal eq1 (body.take (q a))
            let x := (body.drop (q a)).take (q a); let y := (body.drop (2 * q a)).take (q a)
            decide (i < q a) && certBeforeRaw (loc a) i x && certBeforeRaw (loc a) i y &&
            localLERaw (q a) signBits i x y && evalCircuitBit i (tableAt (loc a) i) (x.take i) &&
            !(evalCircuitBit i (tableAt (loc a) i) (y.take i))
          else
            let vec (t : Nat) := (body.drop (t * q a)).take (q a)
            ((List.finRange (q a)).all fun t => !((vec 0)[t.val]?.getD false)) &&
            ((List.finRange (k a)).all fun j =>
              evalCircuitBit (q a) (out a) (vec j.val) != evalCircuitBit (q a) (out a) (vec (j.val + 1))) &&
            ((List.finRange (k a + 1)).all fun u =>
              certBeforeRaw (loc a) (q a) (vec u.val) &&
              ((List.finRange (k a + 1)).all fun v =>
                !decide (u.val < v.val) || compatRaw (q a) signBits (vec u.val) (vec v.val)))
        have hfin : ∀ (m₁ m₂ : Nat), m₁ = m₂ → ∀ (f : Nat → Bool),
            (List.finRange m₁).all (fun g => f g.val) = (List.finRange m₂).all (fun g => f g.val) := by
          rintro _ _ rfl _; rfl
        have hcond : ∀ (eq1 eq2 : Nat) (b : Bool), b = true → eq1 = q a → eq2 = 2 * q a * q a →
            (b && (decide (k a < 2 ^ eq1) &&
              (decide (2 ^ eq2 * stride a ≤ (w a).length) &&
                (List.finRange (2 ^ eq2)).all fun g => rowOk eq1 eq2 g.val))) =
            (if (!decide (k a < 2 ^ q a)) = true then false
             else decide (2 ^ (2 * q a * q a) * stride a ≤ (w a).length) &&
              (List.finRange (2 ^ (2 * q a * q a))).all fun g => rowOk (q a) (2 * q a * q a) g.val) := by
          rintro _ _ _ rfl rfl rfl
          by_cases hkl : k a < 2 ^ q a <;>
            simp only [hkl, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, Bool.true_and, Bool.false_and]
        exact hcond (if fits a = true then q a else 0) (if fits a = true then 2 * q a * q a else 0) (fits a)
          hfe (by simp [hfe]) (by simp [hfe])
      · simp only [fits, hf, decide_false, Bool.false_and]
        by_cases hkl : k a < 2 ^ q a
        · simp only [hkl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hgt : (w a).length < 2 ^ (2 * q a * q a) :=
            Nat.lt_of_not_ge fun h => hf ((two_pow_le_iff_lt_clog _ _).mp h)
          have hmul : 2 ^ (2 * q a * q a) ≤ 2 ^ (2 * q a * q a) * (1 + max (3 * q a) ((k a + 1) * q a)) :=
            Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + max (3 * q a) ((k a + 1) * q a))
          rw [decide_eq_false (show ¬ 2 ^ (2 * q a * q a) * (1 + max (3 * q a) ((k a + 1) * q a)) ≤ (w a).length by omega), Bool.false_and]
        · simp [hkl]

private theorem minRankVerifier_nexp (shift : Nat) (lastBitOnly : Bool) (acceptInvalid : Bool) :
    NEXP₂ fun bits =>
      match readMinRank bits with
      | none => acceptInvalid = true
      | some I => (lastBitOnly = true → I.IsLastBit) ∧ MinRankAtLeast I (I.threshold + shift) := by
  classical
  let s : List Bool × List Bool → List Bool := fun p => frame p.1 p.2
  obtain ⟨hbits, hw⟩ := read_frame (s := s) (w := Prod.fst) (r := Prod.snd) (Writes.input s)
  let q := fun p : List Bool × List Bool => leadingOnes p.1
  let r1 := fun p : List Bool × List Bool => p.1.drop (q p + 1)
  let locF := fun p : List Bool × List Bool => frameHead (r1 p)
  let r2 := fun p : List Bool × List Bool => frameTail (r1 p)
  let out := fun p : List Bool × List Bool => frameHead (r2 p)
  let kB := fun p : List Bool × List Bool => frameTail (r2 p)
  let locT := fun p : List Bool × List Bool => (locF p).drop (leadingOnes (locF p) + 1)
  have hq : Counts s q := hbits.ones
  have h1 := hq.lt hbits.length
  have hr1 : Writes s r1 := hbits.drop (hq.add (Counts.constant s 1))
  have h2 := validFrame_tests hr1
  have hlocF : Writes s locF := frameHead_writes hr1
  have hr2 : Writes s r2 := frameTail_writes hr1
  have h3 := validFrame_tests hr2
  have hout : Writes s out := frameHead_writes hr2
  have hkB : Writes s kB := frameTail_writes hr2
  have hln := hlocF.ones
  have h4 := (hln.lt hlocF.length).and (hln.equal hq)
  have hlocT : Writes s locT := hlocF.drop (hln.add (Counts.constant s 1))
  have h5 := validTable_tests hq hlocT
  have h6 : Checks s fun p => ∀ i : Fin (q p), ∃ C : BooleanCircuit (0 + i.val),
      readCircuit (0 + i.val) (tableAt (locT p) i.val) = some (C, []) :=
    Checks.all hq _ (validCircuit_checks ((Counts.constant _ 0).add (Counts.column s q))
      (tableAt_writes (hlocT.row q) (Counts.column s q)))
  have h7 : Checks s fun p => ∃ C : BooleanCircuit (q p), readCircuit (q p) (out p) = some (C, []) :=
    validCircuit_checks hq hout
  let isValid (p : List Bool × List Bool) : Bool :=
    (((((decide (q p < p.1.length) && validFrame (r1 p)) && validFrame (r2 p)) &&
      (decide (leadingOnes (locF p) < (locF p).length) && decide (leadingOnes (locF p) = q p))) &&
      (readTableExact (q p) (locT p)).isSome) &&
      decide (∀ i : Fin (q p), ∃ C : BooleanCircuit (0 + i.val), readCircuit (0 + i.val) (tableAt (locT p) i.val) = some (C, []))) &&
      decide (∃ C : BooleanCircuit (q p), readCircuit (q p) (out p) = some (C, []))
  have hvalid : Tests s isValid :=
    ((((((h1.and h2).and h3).and h4).and h5).and h6).and h7).same fun p =>
      Bool.eq_iff_iff.mpr <| by
        simp only [isValid, leadingOnes, Bool.and_eq_true]
        have hdc : ∀ {P : Prop} {d₁ d₂ : Decidable P}, @decide P d₁ = true → @decide P d₂ = true := by
          intro P d₁ d₂ h; cases d₁ with | isFalse hn => cases h | isTrue hp => cases d₂ with | isFalse hn => exact (hn hp).elim | isTrue _ => rfl
        exact ⟨fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d, e⟩, f⟩, g⟩, h⟩ => ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, hdc d, hdc e⟩, f⟩, hdc g⟩, hdc h⟩,
          fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d, e⟩, f⟩, g⟩, h⟩ => ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, hdc d, hdc e⟩, f⟩, hdc g⟩, hdc h⟩⟩
  have hlast := ((Counts.constant s 0).lt hq).and
    (Writes.equalWord hout ((Writes.fixed s [false]).append (hq.sub (Counts.constant s 1)).unary))
  have hk0 := (Tests.fixed s (decide (shift = 0))).and (powTwoLeReadNat_tests (Counts.constant s 0) hkB).not
  let fits (p : List Bool × List Bool) : Bool := decide (2 * (q p * q p) < Nat.clog 2 (p.2.length + 1))
  have hfits : Tests s fits := ((Counts.constant s 2).mul (hq.mul hq)).lt (hw.length.add (Counts.constant s 1)).clog
  have heQ := count_cond hfits hq (Counts.constant s 0)
  have h2q := heQ.binaryPower (hw.length.add (Counts.constant s 1)) fun p => by
    dsimp only [fits]; by_cases h : 2 * (q p * q p) < Nat.clog 2 (p.2.length + 1)
    · simp only [h, decide_true, ↓reduceIte]
      have hle : q p ≤ 2 * (q p * q p) := by nlinarith
      exact (Nat.pow_le_pow_right (by decide) hle).trans (((two_pow_le_iff_lt_clog _ _).mpr h).trans (Nat.le_succ _))
    · simp [h]
  have hklt := (powTwoLeReadNat_tests heQ hkB).not
  have hkVal := (lowBitsVal_writes heQ h2q hkB).add (Counts.constant s shift)
  have hchk := checkMinRankValid_tests hq hkVal hlocT hout hw
  have hbody := hk0.or (hfits.and (hklt.and hchk))
  have hcore := (Tests.fixed s lastBitOnly).cond (hlast.and hbody) hbody
  have hres := hvalid.cond hcore (Tests.fixed s acceptInvalid)
  obtain ⟨V, hV⟩ := hres
  have hparse : ∀ p : List Bool × List Bool,
      (isValid p = true → ∃ I : MinRankInstance, readMinRank p.1 = some I ∧
        I.queries = q p ∧
        locT p = table (List.ofFn fun i => encodeCircuit (I.localCircuit i)) ∧
        out p = encodeCircuit I.outputCircuit ∧
        I.threshold = readNat (kB p)) ∧
      (∀ I : MinRankInstance, readMinRank p.1 = some I → isValid p = true) := by
    intro p
    constructor
    · intro hv
      simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at hv
      obtain ⟨⟨⟨⟨⟨⟨hu, vf1⟩, vf2⟩, hlu, hle⟩, ⟨ws, hws⟩⟩, hlocs⟩, ⟨outC, houtC⟩⟩ := hv
      obtain ⟨hwl, hwt⟩ := readTableExact_len hws
      have htab : ∀ i : Fin ws.length, tableAt (locT p) i.val = ws[i.val] := fun i => by
        rw [hwt]
        have h := tableAt_ofFn ws.get i
        rwa [List.ofFn_get] at h
      have hdecS : (decodeLocalCircuits 0 (q p) ws).isSome :=
        (decodeLocalCircuits_some_iff 0 (q p) ws).mpr ⟨hwl, fun i => by
          rw [← htab i]; exact hlocs ⟨i.val, by omega⟩⟩
      obtain ⟨locs, hlocsEq⟩ := Option.isSome_iff_exists.mp hdecS
      obtain ⟨_, hget⟩ := decodeLocalCircuits_get hlocsEq
      have hrfw : readFrameWords (locF p) = some ws :=
        (readFrameWords_eq_iff (locF p) ws).mpr ⟨hlu,
          (show ∀ m, m = q p → readTableExact m ((locF p).drop (leadingOnes (locF p) + 1)) = some ws by
            rintro _ rfl; exact hws) (leadingOnes (locF p)) hle⟩
      let I : MinRankInstance := ⟨q p, fun i => cast (by simp) (locs i), outC, readNat (kB p)⟩
      refine ⟨I, ?_, rfl, ?_, readCircuit_eq_encode houtC, rfl⟩
      · unfold readMinRank
        rw [(hasUnary_iff p.1).mp hu]; simp only [bind, Option.bind_some]
        rw [(validFrame_iff (r1 p)).mp vf1]; simp only [Option.bind_some]
        rw [(validFrame_iff (r2 p)).mp vf2]; simp only [Option.bind_some]
        dsimp only [locF, r1, r2, out, kB, q] at hrfw hlocsEq houtC ⊢
        rw [hrfw]; simp only [Option.bind_some]
        rw [hlocsEq]; simp only [Option.bind_some]
        rw [houtC]; simp [I, q, kB, r2, r1]
      · rw [hwt]; congr 1
        apply List.ext_getElem (by simp [hwl, I]); intro i hi _
        rw [List.getElem_ofFn, hget ⟨i, by omega⟩]; dsimp only [I]
        exact (encodeCircuit_cast' (Nat.zero_add i) (locs ⟨i, by omega⟩)).symm
    · intro I hI
      unfold readMinRank at hI
      cases hu : readUnary p.1 with
      | none => simp [hu] at hI
      | some a1 =>
        rcases a1 with ⟨q', r1'⟩
        obtain ⟨hq', hr1e⟩ := leadingOnes_eq_of_readUnary hu
        subst hr1e
        simp only [hu, bind, Option.bind_some] at hI
        rw [← hq'] at hu hI
        change (readFrame (r1 p)).bind _ = some I at hI
        cases hf1 : readFrame (r1 p) with
        | none => rw [hf1] at hI; cases hI
        | some a2 =>
          have hvf1 : validFrame (r1 p) = true ∧ a2 = (locF p, r2 p) := by
            unfold readFrame at hf1
            cases hu1 : readUnary (r1 p) with
            | none => simp [hu1] at hf1
            | some b1 =>
              rcases b1 with ⟨m1, rb1⟩
              obtain ⟨hm1, hb1⟩ := leadingOnes_eq_of_readUnary hu1
              subst hb1; rw [← hm1] at hu1
              simp only [hu1, bind, Option.bind_some] at hf1
              split at hf1
              · injection hf1 with he; subst he
                have hlt := (hasUnary_iff (r1 p)).mpr hu1
                refine ⟨by simp only [validFrame, decide_eq_true_eq, List.length_drop] at *; omega,
                  Prod.ext (by simp [locF, frameHead]) (by simp [r2, frameTail, List.drop_drop])⟩
              · cases hf1
          obtain ⟨vf1, rfl⟩ := hvf1
          rw [hf1] at hI; simp only [Option.bind_some] at hI
          cases hf2 : readFrame (r2 p) with
          | none => rw [hf2] at hI; cases hI
          | some a3 =>
            have hvf2 : validFrame (r2 p) = true ∧ a3 = (out p, kB p) := by
              unfold readFrame at hf2
              cases hu2 : readUnary (r2 p) with
              | none => simp [hu2] at hf2
              | some b2 =>
                rcases b2 with ⟨m2, rb2⟩
                obtain ⟨hm2, hb2⟩ := leadingOnes_eq_of_readUnary hu2
                subst hb2; rw [← hm2] at hu2
                simp only [hu2, bind, Option.bind_some] at hf2
                split at hf2
                · injection hf2 with he; subst he
                  have hlt := (hasUnary_iff (r2 p)).mpr hu2
                  refine ⟨by simp only [validFrame, decide_eq_true_eq, List.length_drop] at *; omega,
                    Prod.ext (by simp [out, frameHead]) (by simp [kB, frameTail, List.drop_drop])⟩
                · cases hf2
            obtain ⟨vf2, rfl⟩ := hvf2
            rw [hf2] at hI; simp only [Option.bind_some] at hI
            cases hfw : readFrameWords (locF p) with
            | none => rw [hfw] at hI; cases hI
            | some ws =>
              obtain ⟨hlu, hrt⟩ := (readFrameWords_eq_iff (locF p) ws).mp hfw
              rw [hfw] at hI; simp only [Option.bind_some] at hI
              cases hdc : decodeLocalCircuits 0 (q p) ws with
              | none => dsimp only [q] at hdc; rw [hdc] at hI; cases hI
              | some locs =>
                obtain ⟨hwl1, hall1⟩ := (decodeLocalCircuits_some_iff 0 (q p) ws).mp (by simp [hdc])
                obtain ⟨hwl2, hwt⟩ := readTableExact_len hrt
                have hle : leadingOnes (locF p) = q p := by omega
                dsimp only [q] at hdc; rw [hdc] at hI; simp only [Option.bind_some] at hI
                cases hrc : readCircuit (q p) (out p) with
                | none => dsimp only [q] at hrc; rw [hrc] at hI; cases hI
                | some co =>
                  rcases co with ⟨outC, tl⟩
                  cases tl with
                  | cons _ _ => dsimp only [q] at hrc; rw [hrc] at hI; simp at hI
                  | nil =>
                    simp only [isValid, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
                    refine ⟨⟨⟨⟨⟨⟨(hasUnary_iff p.1).mpr hu, vf1⟩, vf2⟩, hlu, hle⟩, ⟨ws, hle ▸ hrt⟩⟩,
                      fun i => ?_⟩, ⟨outC, hrc⟩⟩
                    have htab : tableAt (locT p) i.val = ws[i.val]'(by omega) := by
                      change tableAt ((locF p).drop (leadingOnes (locF p) + 1)) i.val = _
                      rw [hwt]
                      have h := tableAt_ofFn ws.get ⟨i.val, by omega⟩
                      rwa [List.ofFn_get] at h
                    rw [htab]; exact hall1 ⟨i.val, by omega⟩
  have hlast_iff : ∀ I : MinRankInstance,
      (decide (0 < I.queries) && decide (encodeCircuit I.outputCircuit = [false] ++ unary (I.queries - 1))) = true ↔
        I.IsLastBit := fun I => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, MinRankInstance.IsLastBit]
    constructor
    · rintro ⟨hpos, h⟩
      refine ⟨hpos, ?_⟩
      have henc : encodeCircuit (BooleanCircuit.projection ⟨I.queries - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩) =
          [false] ++ unary (I.queries - 1) := by
        simp [encodeCircuit, BooleanCircuit.projection, encodeFields, unary]
      rw [← henc] at h
      have h1 := readCircuit_encode I.outputCircuit []
      rw [h, readCircuit_encode] at h1
      injection h1 with h2; injection h2 with hc; exact hc.symm
    · rintro ⟨hpos, h⟩
      refine ⟨hpos, ?_⟩
      rw [h]; simp [encodeCircuit, BooleanCircuit.projection, encodeFields, unary]
  refine nexp_of_poly_verifier V (C 2 * X ^ 2 + C 2 * X + C 3) ?_ ?_
  · intro x hx
    cases hrx : readMinRank x with
    | none =>
      simp only [hrx] at hx
      refine ⟨[], Nat.zero_le _, ?_⟩
      rw [hV (x, [])]
      have hinv : isValid (x, []) = false := by
        cases hv : isValid (x, []) with
        | false => rfl
        | true => obtain ⟨I, hI, _⟩ := (hparse (x, [])).1 hv; rw [hrx] at hI; cases hI
      simp [hinv, hx]
    | some I =>
      simp only [hrx] at hx
      obtain ⟨hlb, hmr⟩ := hx
      by_cases hk0 : shift = 0 ∧ I.threshold = 0
      · refine ⟨[], Nat.zero_le _, ?_⟩
        rw [hV (x, [])]
        have hv := (hparse (x, [])).2 I hrx
        obtain ⟨J, hJ, hJq, _, hJo, hJk⟩ := (hparse (x, [])).1 hv
        obtain rfl : I = J := Option.some.inj (hrx.symm.trans hJ)
        have hl : lastBitOnly = true → (decide (0 < q (x, [])) && decide (out (x, []) = [false] ++ unary (q (x, []) - 1))) = true := by
          intro hb; rw [← hJq, hJo]; exact (hlast_iff I).mpr (hlb hb)
        have h0' : (decide (shift = 0) && !decide (2 ^ 0 ≤ readNat (kB (x, [])))) = true := by
          simp [hk0.1, ← hJk, hk0.2]
        simp only [hv, ↓reduceIte, h0', Bool.true_or]
        cases lastBitOnly with
        | false => rfl
        | true => simp only [↓reduceIte, hl rfl]; rfl
      · obtain ⟨w, hwl, hwok⟩ := (checkMinRankValid_spec I (I.threshold + shift)).1 hmr
        have hne : I.threshold + shift ≠ 0 := by omega
        have hqlt : I.queries ≤ x.length := by
          have hv := (hparse (x, w)).2 I hrx
          obtain ⟨J, hJ, hJq, _⟩ := (hparse (x, w)).1 hv
          obtain rfl : I = J := Option.some.inj (hrx.symm.trans hJ)
          simp only [isValid, Bool.and_eq_true, decide_eq_true_eq] at hv; omega
        have hbd : w.length ≤ 2 ^ (C 2 * X ^ 2 + C 2 * X + C 3).eval x.length := by
          refine hwl.trans (Nat.pow_le_pow_right (by decide) ?_)
          simp only [eval_add, eval_mul, eval_C, eval_X, sq]
          nlinarith
        refine ⟨w, hbd, ?_⟩
        rw [hV (x, w)]
        have hv := (hparse (x, w)).2 I hrx
        obtain ⟨J, hJ, hJq, hJl, hJo, hJk⟩ := (hparse (x, w)).1 hv
        obtain rfl : I = J := Option.some.inj (hrx.symm.trans hJ)
        have hwok' := hwok
        unfold checkMinRankValid at hwok'
        simp only [hne, ↓reduceIte] at hwok'
        by_cases hlt2 : I.threshold + shift < 2 ^ I.queries
        · simp only [hlt2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, decide_eq_true_eq] at hwok'
          have h2le : 2 ^ (2 * I.queries * I.queries) ≤ w.length :=
            (Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + max (3 * I.queries) ((I.threshold + shift + 1) * I.queries))).trans hwok'.1
          have hfe : fits (x, w) = true := by
            simp only [fits, decide_eq_true_eq, ← hJq, ← Nat.mul_assoc]
            exact (two_pow_le_iff_lt_clog _ _).mp h2le
          have hklte : (!decide (2 ^ q (x, w) ≤ readNat (kB (x, w)))) = true := by
            simp only [← hJq, ← hJk, Bool.not_eq_true', decide_eq_false_iff_not]; omega
          have hlbv : lowBitsVal (q (x, w)) (kB (x, w)) + shift = I.threshold + shift := by
            rw [← hJq, lowBitsVal_eq_readNat _ _ (by omega), ← hJk]
          have hchke : checkMinRankValid (q (x, w)) (lowBitsVal (q (x, w)) (kB (x, w)) + shift)
              (locT (x, w)) (out (x, w)) w = true := by
            rwa [hlbv, ← hJq, hJl, hJo]
          have hl : lastBitOnly = true → (decide (0 < q (x, w)) && decide (out (x, w) = [false] ++ unary (q (x, w) - 1))) = true := by
            intro hb; rw [← hJq, hJo]; exact (hlast_iff I).mpr (hlb hb)
          simp only [hv, hfe, ↓reduceIte, hklte, hchke, Bool.and_true, Bool.or_true]
          cases lastBitOnly with
          | false => rfl
          | true => simp only [↓reduceIte, hl rfl]
        · simp [hlt2] at hwok'
  · intro x w hacc
    rw [hV (x, w), List.head?_cons, Option.some.injEq] at hacc
    cases hv : isValid (x, w) with
    | false =>
      have hnone : readMinRank x = none := by
        cases hrx : readMinRank x with
        | none => rfl
        | some I => exact absurd ((hparse (x, w)).2 I hrx) (by simp [hv])
      simp [hnone, hv] at hacc ⊢; exact hacc
    | true =>
      obtain ⟨I, hI, hJq, hJl, hJo, hJk⟩ := (hparse (x, w)).1 hv
      simp only [hI, hv, ↓reduceIte] at hacc ⊢
      have hboth : (lastBitOnly = true → (decide (0 < q (x, w)) && decide (out (x, w) = [false] ++ unary (q (x, w) - 1))) = true) ∧
          ((decide (shift = 0) && !decide (2 ^ 0 ≤ readNat (kB (x, w)))) ||
            (fits (x, w) && (!decide (2 ^ (if fits (x, w) then q (x, w) else 0) ≤ readNat (kB (x, w))) &&
              checkMinRankValid (q (x, w)) (lowBitsVal (if fits (x, w) then q (x, w) else 0) (kB (x, w)) + shift)
                (locT (x, w)) (out (x, w)) w))) = true := by
        cases lastBitOnly with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hacc; exact ⟨fun h => (by cases h), hacc⟩
        | true => simp only [↓reduceIte, Bool.and_eq_true] at hacc; exact ⟨fun _ => Bool.and_eq_true_iff.mpr hacc.1, hacc.2⟩
      refine ⟨fun hb => ?_, ?_⟩
      · have := hboth.1 hb; rw [← hJq, hJo] at this; exact (hlast_iff I).mp this
      · rcases Bool.or_eq_true _ _ |>.mp hboth.2 with hz | hpos
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, pow_zero] at hz
          rw [show I.threshold + shift = 0 by omega]
          exact (checkMinRankValid_spec I 0).2 [] (by simp [checkMinRankValid])
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hpos
          obtain ⟨hfe, hklt, hchke⟩ := hpos
          simp only [hfe, ↓reduceIte, ← hJq] at hklt hchke
          rw [lowBitsVal_eq_readNat _ _ (by omega), ← hJk, hJl, hJo] at hchke
          exact (checkMinRankValid_spec I (I.threshold + shift)).2 w hchke

theorem minRankHigh_in_nexp : NEXP₂ MinRankHigh := by
  have h := minRankVerifier_nexp 0 false false
  convert h using 1; funext bits
  cases hrx : readMinRank bits <;> simp [MinRankHigh, hrx]

theorem minRankHighLastBit_in_nexp : NEXP₂ MinRankHighLastBit := by
  have h := minRankVerifier_nexp 0 true false
  convert h using 1; funext bits
  cases hrx : readMinRank bits <;> simp [MinRankHighLastBit, hrx]

theorem minRankLow_in_conexp : coNEXP₂ MinRankLow := by
  have h := minRankVerifier_nexp 1 false true
  unfold coNEXP₂; convert h using 1; funext bits
  cases hrx : readMinRank bits <;> simp [MinRankLow, hrx]

/-! ### 2. `NEXP₂`-completeness, `coNEXP₂`-completeness, and G4 gap/barrier transfers -/

theorem g4_exp_gap_of_mip {L : List Bool → Prop} (proto : MIPProtocol L) :
    ∃ G : Generator,
      ∀ x : List Bool,
        let gx := proto.game x
        let I := compileProbeMinRank (compileGame gx (2 ^ (gx.r + 1)))
        G.generate x = encodeMinRank I ∧
        I.IsLastBit ∧
        (L x → IsOptimalCertifiedRank I.system I.outputCircuit.eval (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ μ, IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
          2 ^ x.length * μ < 2 ^ (gx.r + 1)) := by
  obtain ⟨G2, hG2⟩ := g2_exp_gap_of_mip proto
  have hW : Writes (id : List Bool → List Bool) fun x =>
      GlobalRankEncoding.encodeInstance (compileGame (proto.game x) (2 ^ ((proto.game x).r + 1))) :=
    ⟨G2, fun x => (hG2 x).1⟩
  obtain ⟨G, hG⟩ := compileProbeMinRank_writes
    (fun x => compileGame (proto.game x) (2 ^ ((proto.game x).r + 1))) hW
  refine ⟨G, fun x => ⟨hG x, compileProbeMinRank_isLastBit _, fun hlx => ?_, fun hnlx μ hμ => ?_⟩⟩
  · have h := compileProbeMinRank_mu_eq_game (proto.game x) (2 ^ ((proto.game x).r + 1)) _ (proto.complete x hlx)
    rwa [show 2 * 2 ^ (proto.game x).r = 2 ^ ((proto.game x).r + 1) by rw [pow_succ']] at h
  · have hM := (proto.game x).optimalCount_spec
    have hμ' := compileProbeMinRank_mu_eq_game (proto.game x) (2 ^ ((proto.game x).r + 1)) _ hM
    have heq : μ = 2 * (proto.game x).optimalCount := by
      have h1 : μ ≤ 2 * (proto.game x).optimalCount := by
        obtain ⟨H, hRV, hrH⟩ := hμ'.1; exact hμ.2 H _ hRV hrH
      have h2 : 2 * (proto.game x).optimalCount ≤ μ := by
        obtain ⟨H, hRV, hrH⟩ := hμ.1; exact hμ'.2 H _ hRV hrH
      omega
    rw [heq, pow_succ']
    have hs := proto.sound x hnlx _ hM
    calc 2 ^ x.length * (2 * (proto.game x).optimalCount)
        = 2 * (2 ^ x.length * (proto.game x).optimalCount) := by ring
      _ < 2 * 2 ^ (proto.game x).r := Nat.mul_lt_mul_of_pos_left hs (by decide)

theorem g4_exp_gap (hMIP : FeigeLovaszMIP) {L : List Bool → Prop} (hL : NEXP₂ L) :
    ∃ G : Generator,
      ∀ x : List Bool, ∃ gx : SuccinctGame,
        let I := compileProbeMinRank (compileGame gx (2 ^ (gx.r + 1)))
        G.generate x = encodeMinRank I ∧
        I.IsLastBit ∧
        (L x → IsOptimalCertifiedRank I.system I.outputCircuit.eval (2 ^ (gx.r + 1))) ∧
        (¬ L x → ∀ μ, IsOptimalCertifiedRank I.system I.outputCircuit.eval μ →
          2 ^ x.length * μ < 2 ^ (gx.r + 1)) := by
  obtain ⟨proto⟩ := hMIP L hL
  obtain ⟨G, hG⟩ := g4_exp_gap_of_mip proto
  exact ⟨G, fun x => ⟨proto.game x, hG x⟩⟩

theorem minRankHighLastBit_nexp_hard (hMIP : FeigeLovaszMIP) : NEXP₂Hard MinRankHighLastBit := by
  intro L hL
  obtain ⟨G, hG⟩ := g4_exp_gap hMIP hL
  refine ⟨G.generate, ⟨timedGenerator G⟩, fun x => ?_⟩
  obtain ⟨gx, hEq, hlb, hY, hN⟩ := hG x
  constructor
  · intro hlx
    exact ⟨_, hEq ▸ readMinRank_encodeMinRank _, hlb,
      (minRankAtLeast_iff_optimal _ (hY hlx) _).mpr le_rfl⟩
  · rintro ⟨I, hI, _, hmr⟩
    rw [hEq, readMinRank_encodeMinRank] at hI
    obtain rfl := Option.some.inj hI.symm
    by_contra hnlx
    have hμ := compileProbeMinRank_mu_eq_game gx (2 ^ (gx.r + 1)) _ gx.optimalCount_spec
    have hge : 2 ^ (gx.r + 1) ≤ 2 * gx.optimalCount := (minRankAtLeast_iff_optimal _ hμ _).mp hmr
    have hlt := hN hnlx _ hμ
    have hpos : 1 ≤ 2 ^ x.length := Nat.two_pow_pos _
    nlinarith

theorem minRankHighLastBit_nexp_complete (hMIP : FeigeLovaszMIP) :
    NEXP₂Complete MinRankHighLastBit :=
  ⟨minRankHighLastBit_in_nexp, minRankHighLastBit_nexp_hard hMIP⟩

theorem minRankHigh_nexp_hard (hMIP : FeigeLovaszMIP) : NEXP₂Hard MinRankHigh := by
  intro L hL
  obtain ⟨G, hG⟩ := g4_exp_gap hMIP hL
  refine ⟨G.generate, ⟨timedGenerator G⟩, fun x => ?_⟩
  obtain ⟨gx, hEq, _, hY, hN⟩ := hG x
  constructor
  · intro hlx
    exact ⟨_, hEq ▸ readMinRank_encodeMinRank _,
      (minRankAtLeast_iff_optimal _ (hY hlx) _).mpr le_rfl⟩
  · rintro ⟨I, hI, hmr⟩
    rw [hEq, readMinRank_encodeMinRank] at hI
    obtain rfl := Option.some.inj hI.symm
    by_contra hnlx
    have hμ := compileProbeMinRank_mu_eq_game gx (2 ^ (gx.r + 1)) _ gx.optimalCount_spec
    have hge : 2 ^ (gx.r + 1) ≤ 2 * gx.optimalCount := (minRankAtLeast_iff_optimal _ hμ _).mp hmr
    have hlt := hN hnlx _ hμ
    have hpos : 1 ≤ 2 ^ x.length := Nat.two_pow_pos _
    nlinarith

theorem minRankHigh_nexp_complete (hMIP : FeigeLovaszMIP) : NEXP₂Complete MinRankHigh :=
  ⟨minRankHigh_in_nexp, minRankHigh_nexp_hard hMIP⟩

theorem minRankLow_conexp_hard (hMIP : FeigeLovaszMIP) : coNEXP₂Hard MinRankLow := by
  intro L hL
  obtain ⟨proto⟩ := hMIP (fun x => ¬ L x) hL
  obtain ⟨C, hC, _, _⟩ := compileGame_polytime
  have hGame : Writes (id : List Bool → List Bool) (fun x => encodeGame (proto.game x)) :=
    ⟨proto.compile, proto.compile_eq⟩
  obtain ⟨hr, _⟩ := Writes.splitUnary (n := fun x => (proto.game x).r)
    (w := fun x => unary (proto.game x).q₁ ++ (unary (proto.game x).q₂ ++ (unary (proto.game x).a₁ ++ (unary (proto.game x).a₂ ++
      frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₁ j)))
        (frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₂ j))) (encodeCircuit (proto.game x).accept))))))
    (hGame.eq fun x => by unfold encodeGame; simp only [List.append_assoc])
  have hK : Writes (id : List Bool → List Bool) (fun x => encodeNat (2 ^ ((proto.game x).r + 1) - 1)) :=
    (count_replicate (hr.add (Counts.constant id 1)) true).eq fun x =>
      (encodeNat_pow_sub_one ((proto.game x).r + 1) (Nat.succ_pos _)).symm
  have hGlob : Writes (id : List Bool → List Bool) (fun x =>
      GlobalRankEncoding.encodeInstance (compileGame (proto.game x) (2 ^ ((proto.game x).r + 1) - 1))) :=
    ((hGame.pair hK).map ⟨C, rfl⟩).eq fun x => hC (proto.game x) _
  obtain ⟨G, hG⟩ := compileProbeMinRank_writes
    (fun x => compileGame (proto.game x) (2 ^ ((proto.game x).r + 1) - 1)) hGlob
  refine ⟨G.generate, ⟨timedGenerator G⟩, fun x => ?_⟩
  let gx := proto.game x
  let K := 2 ^ (gx.r + 1) - 1
  have hK1 : K + 1 = 2 ^ (gx.r + 1) := by have := Nat.two_pow_pos (gx.r + 1); omega
  have hμ := compileProbeMinRank_mu_eq_game gx K _ gx.optimalCount_spec
  constructor
  · intro hlx
    refine ⟨compileProbeMinRank (compileGame gx K), hG x ▸ readMinRank_encodeMinRank _, ?_⟩
    rw [minRankAtLeast_iff_optimal _ hμ _]
    change ¬ K + 1 ≤ 2 * gx.optimalCount
    rw [hK1, pow_succ']
    have hs := proto.sound x (fun h => h hlx) _ gx.optimalCount_spec
    have hpos : 1 ≤ 2 ^ x.length := Nat.two_pow_pos _
    nlinarith
  · rintro ⟨I, hI, hnmr⟩
    have hGx : G.generate x = encodeMinRank (compileProbeMinRank (compileGame gx K)) := hG x
    rw [hGx, readMinRank_encodeMinRank] at hI
    obtain rfl := Option.some.inj hI.symm
    by_contra hnlx
    have hc := proto.complete x hnlx
    have hμ1 := compileProbeMinRank_mu_eq_game gx K _ hc
    apply hnmr
    rw [minRankAtLeast_iff_optimal _ hμ1 _]
    change K + 1 ≤ 2 * 2 ^ gx.r
    rw [hK1, pow_succ']

theorem minRankLow_conexp_complete (hMIP : FeigeLovaszMIP) : coNEXP₂Complete MinRankLow :=
  ⟨minRankLow_in_conexp, minRankLow_conexp_hard hMIP⟩

theorem trivialMinRank_mem (p : Polynomial Nat) :
    (minRankLastBitGap p).yes (encodeMinRank trivialMinRankYes) ∧
    (minRankLastBitGap p).no (encodeMinRank trivialMinRankNo) ∧
    (minRankGap p).yes (encodeMinRank trivialMinRankYes) ∧
    (minRankGap p).no (encodeMinRank trivialMinRankNo) := by
  have hy : MinRankAtLeast trivialMinRankYes trivialMinRankYes.threshold := fun H _ =>
    (rank_certificate H _ (Completion H _) completion_respects 0).mpr
      ⟨fun _ => zeroTranscript 1, rfl, fun j => j.elim0, fun _ _ h => by omega,
        fun _ i _ h => by simp [zeroTranscript] at h⟩
  have hn : ∀ a, MinRankAtLeast trivialMinRankNo a →
      (max 1 (p.eval (encodeMinRank trivialMinRankNo).length)) ^ 2 * a < trivialMinRankNo.threshold := by
    intro a ha
    have ha0 : a = 0 := by
      by_contra hne
      have hRV := allSigns_relativeValid trivialMinRankNo.system
      have h1 := rank_prefix (by omega : 1 ≤ a) completion_respects (ha _ hRV)
      obtain ⟨v, hv0, halt, _, hcert⟩ := (rank_certificate _ _ _ completion_respects 1).mp h1
      have hf := halt 0
      let z0 : Fin trivialMinRankNo.queries := ⟨0, Nat.zero_lt_one⟩
      have hv0' : v 0 z0 = false := by simp [hv0, zeroTranscript]
      have hv1 : v 1 z0 = true := by
        cases e : v 1 z0 with
        | true => rfl
        | false =>
          apply (hf ?_).elim
          let u0 : Transcript 1 := v 0
          let u1 : Transcript 1 := v 1
          change (BooleanCircuit.projection (0 : Fin 1)).eval u0 = (BooleanCircuit.projection (0 : Fin 1)).eval u1
          rw [BooleanCircuit.eval_projection, BooleanCircuit.eval_projection]
          exact hv0'.trans e.symm
      have hc := (same_certs_completion hRV (v 1)).mpr (hcert 1) z0 Nat.zero_lt_one hv1
      simp [MinRankInstance.system, trivialMinRankNo, BooleanCircuit.eval_constant] at hc
    simp [ha0, trivialMinRankNo]
  exact ⟨⟨trivialMinRankYes, readMinRank_encodeMinRank _, ⟨Nat.zero_lt_one, rfl⟩, hy⟩,
    ⟨trivialMinRankNo, readMinRank_encodeMinRank _, ⟨Nat.zero_lt_one, rfl⟩, hn⟩,
    ⟨trivialMinRankYes, readMinRank_encodeMinRank _, hy⟩,
    ⟨trivialMinRankNo, readMinRank_encodeMinRank _, hn⟩⟩

theorem g4_poly_factor_gap_lastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (minRankLastBitGap p) := by
  obtain ⟨G, hG⟩ := g4_exp_gap hMIP hL
  let q : Polynomial Nat := (p.comp G.queryClock + C 1) ^ 2
  obtain ⟨cut, hcut⟩ := Diagonal.dominates q
  obtain ⟨hY, hN, _, _⟩ := trivialMinRank_mem p
  refine poly_factor_gap_of_generator G cut _ _ hY hN fun x hx => ?_
  obtain ⟨gx, hEq, hlb, hYes, hNo⟩ := hG x
  refine ⟨fun hlx => ⟨_, hEq ▸ readMinRank_encodeMinRank _, hlb,
      (minRankAtLeast_iff_optimal _ (hYes hlx) _).mpr le_rfl⟩,
    fun hnlx => ⟨_, hEq ▸ readMinRank_encodeMinRank _, hlb, fun a ha => ?_⟩⟩
  have hμ := compileProbeMinRank_mu_eq_game gx (2 ^ (gx.r + 1)) _ gx.optimalCount_spec
  have hale : a ≤ 2 * gx.optimalCount := (minRankAtLeast_iff_optimal _ hμ a).mp ha
  have hlen : (G.generate x).length ≤ G.queryClock.eval x.length := generator_output_length G x
  have hfac : max 1 (p.eval (G.generate x).length) ≤ (p.comp G.queryClock).eval x.length + 1 := by
    have hm : p.eval (G.generate x).length ≤ p.eval (G.queryClock.eval x.length) := poly_mono p hlen
    rw [eval_comp]; omega
  have hsq : (max 1 (p.eval (G.generate x).length)) ^ 2 ≤ 2 ^ x.length :=
    (Nat.pow_le_pow_left hfac 2).trans (by simpa [q, eval_pow, eval_add] using hcut x.length hx)
  exact (Nat.mul_le_mul hsq hale).trans_lt (hNo hnlx _ hμ)

theorem g4_poly_factor_gap (hMIP : FeigeLovaszMIP) (p : Polynomial Nat)
    {L : List Bool → Prop} (hL : NEXP₂ L) :
    PolyManyOnePromiseReduction L (minRankGap p) := by
  obtain ⟨G, hG⟩ := g4_poly_factor_gap_lastBit hMIP p hL
  exact ⟨G, fun x =>
    ⟨fun h => let ⟨I, hI, _, hm⟩ := (hG x).1 h; ⟨I, hI, hm⟩,
     fun h => let ⟨I, hI, _, hm⟩ := (hG x).2 h; ⟨I, hI, hm⟩⟩⟩

theorem g4_no_poly_approx_lastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesMinRankLastBit p F := by
  rintro ⟨F, hF⟩
  obtain ⟨L, hL, hnNP⟩ := Diagonal.np_strict.2
  obtain ⟨proto⟩ := hMIP L hL
  obtain ⟨G, hG⟩ := g4_exp_gap_of_mip proto
  have hGame : Writes (id : List Bool → List Bool) (fun x => encodeGame (proto.game x)) :=
    ⟨proto.compile, proto.compile_eq⟩
  obtain ⟨hr, _⟩ := Writes.splitUnary (n := fun x => (proto.game x).r)
    (w := fun x => unary (proto.game x).q₁ ++ (unary (proto.game x).q₂ ++ (unary (proto.game x).a₁ ++ (unary (proto.game x).a₂ ++
      frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₁ j)))
        (frame (frameWords (List.ofFn fun j => encodeCircuit ((proto.game x).question₂ j))) (encodeCircuit (proto.game x).accept))))))
    (hGame.eq fun x => by unfold encodeGame; simp only [List.append_assoc])
  apply hnNP
  refine no_poly_approx_of_exp_gap G (fun x => (proto.game x).r) hr p F ?_ ?_
  · intro x hlx
    obtain ⟨hEq, hlb, hY, _⟩ := hG x
    exact (hF (G.generate x) _ _ (hEq ▸ readMinRank_encodeMinRank _) hlb (hY hlx)).1
  · intro x hnlx
    obtain ⟨hEq, hlb, _, hN⟩ := hG x
    have hμ := compileProbeMinRank_mu_eq_game (proto.game x) (2 ^ ((proto.game x).r + 1)) _ (proto.game x).optimalCount_spec
    exact ⟨2 * (proto.game x).optimalCount,
      (hF (G.generate x) _ _ (hEq ▸ readMinRank_encodeMinRank _) hlb hμ).2,
      hN hnlx _ hμ⟩

theorem g4_no_poly_approx (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ ∃ F : Generator, ApproximatesMinRank p F := by
  rintro ⟨F, hF⟩
  exact g4_no_poly_approx_lastBit hMIP p ⟨F, fun bits I μ hI _ hμ => hF bits I μ hI hμ⟩

theorem g4_no_short_np_certificates_lastBit (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (minRankLastBitGap p) ∧
    ¬ HasShortPromiseCertificates (minRankLastBitGap p).swap :=
  no_short_np_certs_of_nexp_hard fun _ hL => g4_poly_factor_gap_lastBit hMIP p hL

theorem g4_no_short_np_certificates (hMIP : FeigeLovaszMIP) (p : Polynomial Nat) :
    ¬ HasShortPromiseCertificates (minRankGap p) ∧
    ¬ HasShortPromiseCertificates (minRankGap p).swap :=
  no_short_np_certs_of_nexp_hard fun _ hL => g4_poly_factor_gap hMIP p hL

theorem g4_no_nsubexp_separator_lastBit (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankLastBitGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankLastBitGap p).swap) :=
  no_nsubexp_sep_of_nexp_hard hSep fun _ hL => g4_poly_factor_gap_lastBit hMIP p hL

theorem g4_no_nsubexp_separator (hMIP : FeigeLovaszMIP) (hSep : NExpNotNSubexp)
    (p : Polynomial Nat) :
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankGap p)) ∧
    (¬ ∃ S, NSUBEXP₂ S ∧ SeparatesPromise S (minRankGap p).swap) :=
  no_nsubexp_sep_of_nexp_hard hSep fun _ hL => g4_poly_factor_gap hMIP p hL

end NPOracle.GameComplexity
