import Theoretical.WeakList.WeakListAlgoModel
import Theoretical.WeakList.WeakListGauss
import Theoretical.Hierarchy.Field.BinaryResidueEncoding
import Theoretical.Hierarchy.Field.ResidueUniformProduct
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Machines.BitOracle.BitTableSearch
import Theoretical.Hierarchy.Toda.TodaUniform
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle.WeakList

open BinaryIrreducible BinaryResidue BinaryResidue.Uniform BitEmit
open AdaptiveSATBlocks SATQueryCertificate ThresholdEncoding TodaExistential.Timed

section BinaryFieldHom

private theorem coeffs_eq_zero_iff {h : Nat} (a : Coefficients h) :
    coeffs a = List.replicate h false ↔ a = fun _ => 0 := by
  constructor
  · intro he
    funext i
    have hi : i.val < h := i.isLt
    have h1 := congrArg (fun l => l[i.val]?) he
    simp only [coeffs, List.getElem?_ofFn, hi, ↓reduceDIte, List.getElem?_replicate, ↓reduceIte,
      Option.some.injEq] at h1
    change coefficientCode (a i) = false at h1
    have h0 : coefficientCode (0 : ZMod 2) = false := rfl
    exact coefficientCode.injective (h1.trans h0.symm)
  · rintro rfl
    refine List.ext_getElem (by simp [coeffs]) fun i hi _ => ?_
    simp [coeffs, List.getElem_replicate]
    rfl

private theorem qval_mul {h : Nat} (hh : 0 < h) (modulus a b : Coefficients h) :
    quotientValue modulus (BinaryResidue.multiply modulus a b) =
      quotientValue modulus a * quotientValue modulus b :=
  quotient_multiply hh modulus a b

theorem fastInvIter_quotient {h : Nat} (hh : 0 < h) (modulus a : Coefficients h) :
    ∀ k : Nat,
      quotientValue modulus (fastInvIter modulus (oneCoeffs h, BinaryResidue.multiply modulus a a) k).1 =
        (quotientValue modulus a) ^ (2 ^ (k + 1) - 2) ∧
      quotientValue modulus (fastInvIter modulus (oneCoeffs h, BinaryResidue.multiply modulus a a) k).2 =
        (quotientValue modulus a) ^ (2 ^ (k + 1)) := by
  intro k; induction k with
  | zero =>
    simp only [fastInvIter, Nat.zero_add, pow_one, Nat.sub_self, pow_zero]
    exact ⟨quotient_one hh modulus, by rw [qval_mul hh, sq]⟩
  | succ k ih =>
    simp only [fastInvIter, fastInvStep]
    obtain ⟨h1, h2⟩ := ih
    have hge : 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    constructor
    · rw [qval_mul hh, h1, h2, ← pow_add]
      congr 1; rw [pow_succ (2 : Nat) (k + 1)]; omega
    · rw [qval_mul hh, h2, ← pow_add]
      congr 1; rw [pow_succ (2 : Nat) (k + 1)]; omega

theorem residue_card {h : Nat} (modulus : Coefficients h) :
    Nat.card (Residue modulus) = 2 ^ h := by
  have hb := quotient_value_bijective modulus
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem quotient_fastInv {h : Nat} (hh : 0 < h) (modulus a : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] :
    quotientValue modulus (fastInv modulus a) = (quotientValue modulus a)⁻¹ := by
  let : Fintype (Residue modulus) :=
    Fintype.ofBijective (quotientValue modulus) (quotient_value_bijective modulus)
  unfold fastInv
  by_cases hz : coeffs a = List.replicate h false
  · rw [decide_eq_true hz, ite_eq_left rfl]
    have ha := (coeffs_eq_zero_iff a).mp hz
    subst ha; rw [quotient_zero, inv_zero]
  · rw [decide_eq_false hz, ite_eq_right (by decide)]
    have hne : quotientValue modulus a ≠ 0 := by
      intro h0
      rw [← quotient_zero modulus] at h0
      exact hz ((coeffs_eq_zero_iff a).mpr ((quotient_value_bijective modulus).injective h0))
    have hit := (fastInvIter_quotient hh modulus a (h - 1)).1
    rw [show h - 1 + 1 = h by omega] at hit
    rw [hit]
    have hcard : Fintype.card (Residue modulus) = 2 ^ h := by
      rw [← Nat.card_eq_fintype_card, residue_card]
    have hferm := FiniteField.pow_card_sub_one_eq_one (quotientValue modulus a) hne
    rw [hcard] at hferm
    have hmul : quotientValue modulus a * (quotientValue modulus a) ^ (2 ^ h - 2) = 1 := by
      rw [← pow_succ', show 2 ^ h - 2 + 1 = 2 ^ h - 1 by
        have : 2 ≤ 2 ^ h := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
        omega, hferm]
    exact (eq_inv_of_mul_eq_one_right hmul)

theorem residue_charP {h : Nat} (modulus : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] :
    CharP (Residue modulus) 2 := by
  have h2 : (2 : Residue modulus) = 0 := by
    have : (AdjoinRoot.of (monicCandidate h modulus)) (2 : ZMod 2) = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
    rwa [map_ofNat] at this
  constructor
  intro k
  constructor
  · intro hk
    rw [show k = 2 * (k / 2) + k % 2 from (Nat.div_add_mod k 2).symm] at hk
    push_cast at hk
    rw [h2, zero_mul, zero_add] at hk
    have hm := Nat.mod_lt k (by decide : 0 < 2)
    interval_cases hmv : k % 2
    · exact Nat.dvd_of_mod_eq_zero hmv
    · rw [Nat.cast_one] at hk; exact (one_ne_zero hk).elim
  · rintro ⟨m, rfl⟩; push_cast; rw [h2, zero_mul]

/-- Homomorphism from the executable binary-field ops to the mathematical field `Residue modulus`. -/
theorem hom_ofBinary {h : Nat} (hh : 0 < h) (modulus : Coefficients h)
    [hirr : Fact (Irreducible (monicCandidate h modulus))] [DecidableEq (Residue modulus)] :
    RingOps.Hom (RingOps.ofBinary h modulus) (RingOps.ofField (Residue modulus))
      (quotientValue modulus) where
  map_zero := quotient_zero modulus
  map_one := quotient_one hh modulus
  map_add a b := quotient_add modulus a b
  map_sub a b := by
    have : CharP (Residue modulus) 2 := residue_charP modulus
    change quotientValue modulus (BinaryResidue.add a b) = quotientValue modulus a - quotientValue modulus b
    rw [quotient_add, CharTwo.sub_eq_add]
  map_mul a b := quotient_multiply hh modulus a b
  map_inv a := quotient_fastInv hh modulus a
  map_eq a b := by
    change decide (coeffs a = coeffs b) = decide (quotientValue modulus a = quotientValue modulus b)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro he
      have hab : a = b := by
        apply (vectorCode h).injective
        funext i
        have hi := congrArg (fun l => l[i.val]?) he
        simpa [coeffs, i.isLt] using hi
      rw [hab]
    · intro he
      rw [(quotient_value_bijective modulus).injective he]

theorem binAbscissas_inj_nonzero {h J : Nat} (hJ : J + 1 ≤ 2 ^ h) (modulus : Coefficients h) :
    Function.Injective (fun j : Fin J => quotientValue modulus (binAbscissas h J j)) ∧
    ∀ j : Fin J, quotientValue modulus (binAbscissas h J j) ≠ 0 := by
  have hbits : ∀ x y : Nat, x < 2 ^ h → y < 2 ^ h →
      lowEntry h x = lowEntry h y → x = y := by
    intro x y hx hy he
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · have h1 := congrFun (congrArg (vectorCode h) he) ⟨i, hi⟩
      simpa [lowEntry] using h1
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]
  constructor
  · intro j₁ j₂ he
    have hl := (quotient_value_bijective modulus).injective he
    have := hbits (j₁.val + 1) (j₂.val + 1) (by omega) (by omega) hl
    exact Fin.ext (by omega)
  · intro j h0
    rw [← quotient_zero modulus] at h0
    have hl := (quotient_value_bijective modulus).injective h0
    have hzero : lowEntry h 0 = fun _ => 0 := by
      apply (vectorCode h).injective; funext i
      simp [lowEntry]; rfl
    rw [← hzero] at hl
    have := hbits (j.val + 1) 0 (by omega) (Nat.pos_of_ne_zero (by positivity)) hl
    omega

end BinaryFieldHom

section EncHelpers

theorem encOpt_length (w : Nat) (o : Option (List Bool)) (ho : ∀ b, o = some b → b.length = w) :
    (encOpt w o).length = w + 1 := by
  cases o with
  | none => simp [encOpt]
  | some b => simp [encOpt, ho b rfl]

theorem encField_length {h : Nat} (x : Coefficients h) : (encField x).length = h := by
  simp [encField, coeffs]

theorem encVec_length {n : Nat} (w : Nat) (f : Fin n → List Bool) (hf : ∀ i, (f i).length = w) :
    (encVec f).length = n * w := by
  induction n with
  | zero => simp [encVec]
  | succ n ih =>
    unfold encVec
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0]
    have := ih (fun i => f i.succ) (fun i => hf i.succ)
    unfold encVec at this
    rw [this, Nat.succ_mul, Nat.add_comm]

theorem encVec_eq_flatMap {n : Nat} (f : Fin n → List Bool) :
    encVec f = (List.finRange n).flatMap f := by
  unfold encVec; rw [List.ofFn_eq_map, List.flatMap_def]

theorem encVec_get_slice {n : Nat} (w : Nat) (f : Fin n → List Bool) (hf : ∀ i, (f i).length = w)
    (i : Fin n) : ((encVec f).drop (i.val * w)).take w = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold encVec; rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · simp [List.take_left' (hf 0)]
    · intro j
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm (j.val * w) w, ← List.drop_drop,
        List.drop_left' (hf 0)]
      exact ih (fun k => f k.succ) (fun k => hf k.succ) j

theorem encFieldVec_length {h n : Nat} (v : Fin n → Coefficients h) :
    (encFieldVec v).length = n * h :=
  encVec_length h _ fun _ => encField_length _

theorem encFieldMat_length {h m n : Nat} (A : Fin m → Fin n → Coefficients h) :
    (encFieldMat A).length = m * (n * h) :=
  encVec_length (n * h) _ fun _ => encFieldVec_length _

theorem encSudanNode_length {h D K L : Nat} (nd : SudanNode (Coefficients h) D K L) :
    (encSudanNode nd).length = (D + 1) * h + K * (L * h) := by
  simp [encSudanNode, encFieldVec_length, encFieldMat_length]

theorem encOptVec_length {β : Type} {n : Nat} (w : Nat) (enc : β → List Bool)
    (henc : ∀ x, (enc x).length = w) (xs : Fin n → Option β) :
    (encOptVec w enc xs).length = n * (w + 1) :=
  encVec_length (w + 1) _ fun i => encOpt_length w _ fun b hb => by
    cases h : xs i with
    | none => rw [h] at hb; cases hb
    | some x => rw [h, Option.map_some, Option.some.injEq] at hb; rw [← hb, henc x]

/-- Bundled binary-field context for `BitEmit` writers. -/
structure BinaryCtx {A : Type} (s : A → List Bool) where
  h : A → Nat
  modulus : ∀ a, Coefficients (h a)
  hh : Counts s h
  hm : Writes s (fun a => coeffs (modulus a))

def BinaryCtx.reindex {A B : Type} {s : A → List Bool} (ctx : BinaryCtx s) (u : B → A) :
    BinaryCtx (fun b => s (u b)) where
  h b := ctx.h (u b)
  modulus b := ctx.modulus (u b)
  hh := ctx.hh.reindex u
  hm := ctx.hm.reindex u

def BinaryCtx.pull {A B : Type} {s : A → List Bool} {t : B → List Bool}
    (ctx : BinaryCtx s) (u : B → A) (hu : Writes t (fun b => s (u b))) :
    BinaryCtx t where
  h b := ctx.h (u b)
  modulus b := ctx.modulus (u b)
  hh := ctx.hh.pull u hu
  hm := ctx.hm.pull u hu

def BinaryCtx.row {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) (n : A → Nat) :
    BinaryCtx (rowInput s n) where
  h z := ctx.h z.1
  modulus z := ctx.modulus z.1
  hh := ctx.hh.row n
  hm := ctx.hm.row n

theorem Writes.encVec_w {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (f : ∀ a, Fin (n a) → List Bool)
    (hf : Writes (rowInput s n) (fun z => f z.1 z.2)) :
    Writes s (fun a => encVec (f a)) :=
  (Writes.rows hn f hf).eq fun a => (encVec_eq_flatMap (f a)).symm

theorem Writes.encVec_get {A : Type} {s : A → List Bool} {n w : A → Nat}
    {f : ∀ a, Fin (n a) → List Bool} (hw : Counts s w)
    (hf_len : ∀ a i, (f a i).length = w a)
    (hv : Writes s (fun a => encVec (f a)))
    (i : ∀ a, Fin (n a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => f a (i a)) :=
  ((hv.drop (hi.mul hw)).take hw).eq fun a => encVec_get_slice (w a) (f a) (hf_len a) (i a)

theorem Writes.zeros {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) :
    Writes s (fun a => List.replicate (n a) false) := by
  refine (Writes.digits hn (fun _ _ => false) (Writes.fixed _ [false])).eq fun a => ?_
  exact List.ext_getElem (by simp) fun i hi _ => by simp [List.getElem_replicate]

theorem Writes.encOpt_none {A : Type} {s : A → List Bool} {w : A → Nat} (hw : Counts s w) :
    Writes s (fun a => encOpt (w a) none) :=
  (Writes.fixed s [false]).append (Writes.zeros hw)

theorem Writes.encOpt_some {A : Type} {s : A → List Bool} {w : A → Nat} {f : A → List Bool}
    (hf : Writes s f) : Writes s (fun a => encOpt (w a) (some (f a))) :=
  (Writes.fixed s [true]).append hf

theorem Writes.encOpt_isSome {A : Type} {s : A → List Bool} {w : A → Nat}
    {o : A → Option (List Bool)} (ho : Writes s (fun a => encOpt (w a) (o a))) :
    Tests s (fun a => (o a).isSome) :=
  ho.head.same fun a => by cases o a <;> rfl

theorem Writes.encOpt_payload {A : Type} {s : A → List Bool} {w : A → Nat}
    {o : A → Option (List Bool)} (ho : Writes s (fun a => encOpt (w a) (o a))) :
    Writes s (fun a => (o a).getD (List.replicate (w a) false)) :=
  (ho.drop (Counts.constant s 1)).eq fun a => by cases o a <;> rfl

theorem Counts.findFirst_w {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (p : ∀ a, Fin (n a) → Bool)
    (hp : Tests (rowInput s n) (fun z => p z.1 z.2)) :
    Counts s (fun a => findFirst (p a)) := by
  have bits : Writes s (fun a => List.ofFn fun i : Fin (n a) => !p a i) :=
    Writes.digits hn (fun a i => !p a i) hp.not
  refine bits.ones.same fun a => ?_
  have aux : ∀ (m : Nat) (q : Fin m → Bool),
      (indexOnes.apply false (List.ofFn fun i : Fin m => !q i)).length = findFirst q := by
    intro m; induction m with
    | zero => intro q; rfl
    | succ m ih =>
      intro q
      rw [List.ofFn_succ, findFirst, List.finRange_succ, List.find?_cons]
      cases h0 : q 0 with
      | true =>
        simp only [Bool.not_true]
        have h := first_ones 0 (List.ofFn fun i : Fin m => !q i.succ)
        change (indexOnes.apply false (false :: List.ofFn fun i : Fin m => !q i.succ)).length = 0
        rw [show indexOnes.apply false (false :: List.ofFn fun i : Fin m => !q i.succ) = [] from h]; rfl
      | false =>
        simp only [Bool.not_false, List.find?_map]
        have hstep : indexOnes.apply false (true :: List.ofFn fun i : Fin m => !q i.succ) =
            true :: indexOnes.apply false (List.ofFn fun i : Fin m => !q i.succ) := by
          have h1 := first_ones 1 (List.ofFn fun i : Fin m => !q i.succ)
          exact rfl
        have hlen : (indexOnes.apply false (true :: List.ofFn fun i : Fin m => !q i.succ)).length =
            (indexOnes.apply false (List.ofFn fun i : Fin m => !q i.succ)).length + 1 := rfl
        rw [hlen, ih (fun i => q i.succ)]
        unfold findFirst
        rw [show (q ∘ Fin.succ) = (fun i : Fin m => q i.succ) from rfl]
        cases (List.finRange m).find? (fun i => q i.succ) <;> rfl
  exact aux (n a) (p a)

theorem Writes.compactOpt_w {A : Type} {s : A → List Bool} {β : A → Type}
    {n k w : A → Nat} (enc : ∀ a, β a → List Bool)
    (henc : ∀ a x, (enc a x).length = w a)
    {xs : ∀ a, Fin (n a) → Option (β a)}
    (hn : Counts s n) (hk : Counts s k) (hw : Counts s w)
    (hxs : Writes s (fun a => encOptVec (w a) (enc a) (xs a))) :
    Writes s (fun a => encOptVec (w a) (enc a) (compactOpt (k a) (xs a))) := by
  let prefixKept (a : A) (t : Nat) : List (β a) :=
    ((List.ofFn (xs a)).take t).filterMap id
  let state (a : A) (t : Nat) : List Bool :=
    frame (unary (prefixKept a t).length) ((prefixKept a t).flatMap (enc a))
  have hflat_len (a : A) (l : List (β a)) : (l.flatMap (enc a)).length = l.length * w a := by
    induction l with
    | nil => simp
    | cons x l ih => simp [List.flatMap_cons, henc a x, ih, Nat.succ_mul, Nat.add_comm]
  have hst_len (a : A) (t : Nat) : (state a t).length ≤ (n a + 2) + (n a + 2) + n a * w a + 2 := by
    have hpk : (prefixKept a t).length ≤ n a := by
      calc (prefixKept a t).length ≤ ((List.ofFn (xs a)).take t).length := List.length_filterMap_le _ _
        _ ≤ (List.ofFn (xs a)).length := List.length_take_le' _ _
        _ = n a := List.length_ofFn
    simp only [state, frame, List.length_append, unary_length, hflat_len]
    have hmul : (prefixKept a t).length * w a ≤ n a * w a := Nat.mul_le_mul_right _ hpk
    omega
  have hcap : Counts s (fun a => (n a + 2) + (n a + 2) + n a * w a + 2) :=
    (((hn.add (Counts.constant _ 2)).add (hn.add (Counts.constant _ 2))).add (hn.mul hw)).add (Counts.constant _ 2)
  have hinit : Writes s (fun a => state a 0) :=
    ((Writes.fixed s [false]).pair (Writes.fixed s [])).eq fun _ => rfl
  have hiter : Writes s (fun a => state a (n a)) := by
    refine Writes.boundedSteps hn hcap state hinit ?_ fun a t _ => hst_len a t
    intro u src idx cur
    have hxs' := hxs.pull Sigma.fst src
    have hw' := hw.pull Sigma.fst src
    obtain ⟨uCnt, payload⟩ := read_frame (s := u)
      (w := fun z => unary (prefixKept z.1 z.2.val).length)
      (r := fun z => (prefixKept z.1 z.2.val).flatMap (enc z.1)) cur
    have hcnt : Counts u (fun z => (prefixKept z.1 z.2.val).length) :=
      (uCnt.map (stream indexOnes false)).eq fun z => by
        simpa using first_ones (prefixKept z.1 z.2.val).length []
    have hslot : Writes u (fun z => encOpt (w z.1) ((xs z.1 z.2).map (enc z.1))) :=
      Writes.encVec_get (n := fun z => n z.1) (w := fun z => w z.1 + 1)
        (f := fun z i => encOpt (w z.1) ((xs z.1 i).map (enc z.1)))
        (hw'.add (Counts.constant _ 1))
        (fun z i => encOpt_length _ _ fun b hb => by
          cases h : xs z.1 i <;> simp [h] at hb; rw [← hb, henc])
        (hxs'.eq fun _ => rfl) (fun z => z.2) idx
    have hflag := Writes.encOpt_isSome hslot
    have hpay := Writes.encOpt_payload hslot
    refine (Writes.branch hflag
      ((hcnt.add (Counts.constant _ 1)).unary.pair (payload.append hpay))
      cur).eq fun z => ?_
    have htake : (List.ofFn (xs z.1)).take (z.2.val + 1) =
        (List.ofFn (xs z.1)).take z.2.val ++ [xs z.1 z.2] := by
      rw [List.take_add_one, List.getElem?_ofFn, dite_eq_left z.2.isLt, Option.toList_some]
    cases hx : xs z.1 z.2 with
    | none =>
      simp [prefixKept, htake, hx, state]
    | some x =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.getD_some,
        state, prefixKept, htake, hx, List.filterMap_append, List.filterMap_cons, id_eq,
        List.filterMap_nil, List.length_append, List.length_singleton, List.flatMap_append,
        List.flatMap_singleton]
  obtain ⟨uCnt, hflat⟩ := read_frame (s := s)
    (w := fun a => unary (prefixKept a (n a)).length)
    (r := fun a => (prefixKept a (n a)).flatMap (enc a)) hiter
  have hcnt : Counts s (fun a => (prefixKept a (n a)).length) :=
    (uCnt.map (stream indexOnes false)).eq fun a => by
      simpa using first_ones (prefixKept a (n a)).length []
  refine Writes.encVec_w hk (fun a j => encOpt (w a) ((compactOpt (k a) (xs a) j).map (enc a))) ?_
  have hj := Counts.column s k
  have hcnt' := hcnt.row k
  have hflat' := hflat.row k
  have hw' := hw.row k
  have hslice := (hflat'.drop (hj.mul hw')).take hw'
  refine (Writes.branch (hj.lt hcnt')
    (Writes.encOpt_some (w := fun z => w z.1) hslice)
    (Writes.encOpt_none hw')).eq fun z => ?_
  have hpk_eq : prefixKept z.1 (n z.1) = (List.ofFn (xs z.1)).filterMap id := by
    simp [prefixKept, List.take_of_length_le (show (List.ofFn (xs z.1)).length ≤ n z.1 by simp)]
  have hget_slice : ∀ (l : List (β z.1)) (idx : Nat) (hlt : idx < l.length),
      ((l.flatMap (enc z.1)).drop (idx * w z.1)).take (w z.1) = enc z.1 l[idx] := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons x l ih =>
      intro idx hlt; cases idx with
      | zero => simp [List.flatMap_cons, List.take_left' (henc z.1 x)]
      | succ idx =>
        rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (idx * w z.1) (w z.1),
          ← List.drop_drop, List.drop_left' (henc z.1 x)]
        exact ih idx (by simpa using hlt)
  unfold compactOpt
  by_cases hlt : z.2.val < (prefixKept z.1 (n z.1)).length
  · rw [decide_eq_true hlt, ite_eq_left rfl, ← hpk_eq, List.getElem?_eq_getElem hlt,
      Option.map_some, hget_slice _ _ hlt]
  · rw [decide_eq_false hlt, ite_eq_right (by decide), ← hpk_eq, List.getElem?_eq_none (by omega),
      Option.map_none]

theorem Counts.max_w {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => max (m a) (n a)) :=
  (Writes.branch (hm.le hn) hn hm).eq fun a => by
    by_cases h : m a ≤ n a <;> simp [h, Nat.le_of_not_ge]

end EncHelpers

section FastFieldWriters

theorem fast_zero_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) :
    Writes s (fun a => encField (RingOps.ofBinary (ctx.h a) (ctx.modulus a)).zero) :=
  (Writes.zeros ctx.hh).eq fun _a => ((coeffs_eq_zero_iff (fun _ => 0)).mpr rfl).symm

theorem fast_one_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s) :
    Writes s (fun a => encField (RingOps.ofBinary (ctx.h a) (ctx.modulus a)).one) := by
  refine (Writes.digits ctx.hh (fun a i => decide (i.val = 0))
    ((Counts.column s ctx.h).equal (Counts.constant _ 0))).eq fun a => ?_
  refine List.ext_getElem (by simp [encField, coeffs]) fun i hi _ => ?_
  simp only [encField, coeffs, List.getElem_ofFn]
  change decide (i = 0) = coefficientCode (oneCoeffs (ctx.h a) ⟨i, _⟩)
  unfold oneCoeffs; dsimp only
  by_cases h0 : i = 0 <;> simp [h0] <;> rfl

theorem fast_add_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s)
    {x y : ∀ a, Coefficients (ctx.h a)}
    (hx : Writes s (fun a => encField (x a))) (hy : Writes s (fun a => encField (y a))) :
    Writes s (fun a => encField (BinaryResidue.add (x a) (y a))) :=
  add_writer ctx.hh hx hy

private def reduceStep {h : Nat} (modulus a b : Coefficients h) : Nat → Nat → ZMod 2
  | 0 => productCoeff a b
  | k + 1 => cancelCoeff modulus (h - 1 - k) (reduceStep modulus a b k)

private theorem reduceStep_eq {h : Nat} (modulus a b : Coefficients h) :
    ∀ k ≤ h, reduceCoeffs modulus (h - k) (reduceStep modulus a b k) =
      reduceCoeffs modulus h (productCoeff a b) := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    rw [show h - k = (h - (k + 1)) + 1 by omega, reduceCoeffs] at hprev
    rw [show reduceStep modulus a b (k + 1) = cancelCoeff modulus (h - (k + 1)) (reduceStep modulus a b k) by
      change cancelCoeff modulus (h - 1 - k) (reduceStep modulus a b k) = _
      rw [show h - 1 - k = h - (k + 1) by omega]]
    exact hprev

theorem fast_multiply_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s)
    {x y : ∀ a, Coefficients (ctx.h a)}
    (hx : Writes s (fun a => encField (x a))) (hy : Writes s (fun a => encField (y a))) :
    Writes s (fun a => encField (BinaryResidue.multiply (ctx.modulus a) (x a) (y a))) := by
  let twoH (a : A) := 2 * ctx.h a
  let st (a : A) (k : Nat) : List Bool :=
    List.ofFn fun i : Fin (twoH a) => coefficientCode (reduceStep (ctx.modulus a) (x a) (y a) k i.val)
  have h2h : Counts s twoH := (Counts.constant s 2).mul ctx.hh
  have hinit : Writes s (fun a => st a 0) :=
    Writes.digits h2h _ (product (hx.row twoH) (hy.row twoH) (Counts.column s twoH))
  have hiter : Writes s (fun a => st a (ctx.h a)) := by
    refine Writes.countdown ctx.hh st hinit ?_ fun a _ _ => by simp [st]
    intro u src shift cur
    have hh' := ctx.hh.pull Sigma.fst src
    have hm' := ctx.hm.pull Sigma.fst src
    have h2h' : Counts u (fun z => twoH z.1) := (Counts.constant u 2).mul hh'
    refine Writes.digits h2h' _ ?_
    let r := fun z : Rows ctx.h => twoH z.1
    have i := Counts.column u r
    have sh := shift.row r
    have hrr := hh'.row r
    have hmrr := hm'.row r
    have curR := cur.row r
    have lead := curR.bit (hrr.add sh)
    have old := curR.bit i
    have modB : Tests (rowInput u r) (fun v => if hle : ctx.h v.1.1 - (v.1.2.val + 1) ≤ v.2.val then
        coefficientCode (encodedCoeff (ctx.modulus v.1.1) (v.2.val - (ctx.h v.1.1 - (v.1.2.val + 1)))) else false) :=
      (Writes.branch (sh.le i) (read_monic hrr hmrr (i.sub sh)) (Writes.fixed _ [false])).eq fun v => by
        by_cases hle : ctx.h v.1.1 - (v.1.2.val + 1) ≤ v.2.val <;> simp [hle]
    refine (old.xor (lead.and modB)).same fun v => ?_
    have hlt_lead : ctx.h v.1.1 + (ctx.h v.1.1 - (v.1.2.val + 1)) < twoH v.1.1 := by
      dsimp only [twoH]; omega
    have hlt_i : v.2.val < twoH v.1.1 := v.2.isLt
    have hlead_eq : (st v.1.1 v.1.2.val)[ctx.h v.1.1 + (ctx.h v.1.1 - (v.1.2.val + 1))]?.getD false =
        coefficientCode (reduceStep (ctx.modulus v.1.1) (x v.1.1) (y v.1.1) v.1.2.val
          (ctx.h v.1.1 + (ctx.h v.1.1 - (v.1.2.val + 1)))) := by
      simp [st, hlt_lead]
    have hold_eq : (st v.1.1 v.1.2.val)[v.2.val]?.getD false =
        coefficientCode (reduceStep (ctx.modulus v.1.1) (x v.1.1) (y v.1.1) v.1.2.val v.2.val) := by
      simp [st, hlt_i]
    have hsub_eq : ctx.h v.1.1 - (v.1.2.val + 1) = ctx.h v.1.1 - 1 - v.1.2.val := by omega
    have hstep_def : reduceStep (ctx.modulus v.1.1) (x v.1.1) (y v.1.1) (v.1.2.val + 1) v.2.val =
        cancelCoeff (ctx.modulus v.1.1) (ctx.h v.1.1 - 1 - v.1.2.val)
          (reduceStep (ctx.modulus v.1.1) (x v.1.1) (y v.1.1) v.1.2.val) v.2.val := rfl
    change (Bool.xor ((st v.1.1 v.1.2.val)[v.2.val]?.getD false)
        (((st v.1.1 v.1.2.val)[ctx.h v.1.1 + (ctx.h v.1.1 - (v.1.2.val + 1))]?.getD false) && _)) =
      coefficientCode (reduceStep (ctx.modulus v.1.1) (x v.1.1) (y v.1.1) (v.1.2.val + 1) v.2.val)
    rw [hlead_eq, hold_eq, hstep_def, cancelCoeff, ← hsub_eq]
    dsimp only
    have hz2 : ∀ p q r' : ZMod 2,
        Bool.xor (coefficientCode p) (coefficientCode q && coefficientCode r') =
          coefficientCode (p - q * r') := by decide
    by_cases hle : ctx.h v.1.1 - (v.1.2.val + 1) ≤ v.2.val
    · rw [dite_eq_left hle, ite_eq_left hle]; exact hz2 _ _ _
    · rw [dite_eq_right hle, ite_eq_right hle]; exact hz2 _ _ 0
  refine (hiter.take ctx.hh).eq fun a => ?_
  have hred := reduceStep_eq (ctx.modulus a) (x a) (y a) (ctx.h a) le_rfl
  rw [Nat.sub_self, reduceCoeffs] at hred
  refine List.ext_getElem (by simp [st, twoH, encField, coeffs]; omega) fun i hi _ => ?_
  have hih : i < ctx.h a := by simp [st, twoH] at hi; omega
  simp only [st, encField, coeffs, BinaryResidue.multiply, List.getElem_take, List.getElem_ofFn]
  exact congrArg coefficientCode (congrFun hred i)

theorem fast_inverse_writer {A : Type} {s : A → List Bool} (ctx : BinaryCtx s)
    {x : ∀ a, Coefficients (ctx.h a)}
    (hx : Writes s (fun a => encField (x a))) :
    Writes s (fun a => encField (fastInv (ctx.modulus a) (x a))) := by
  let a2 (a : A) := BinaryResidue.multiply (ctx.modulus a) (x a) (x a)
  let st (a : A) (k : Nat) : List Bool :=
    let p := fastInvIter (ctx.modulus a) (oneCoeffs (ctx.h a), a2 a) k
    encField p.1 ++ encField p.2
  have ha2 : Writes s (fun a => encField (a2 a)) := fast_multiply_writer ctx hx hx
  have hinit : Writes s (fun a => st a 0) := (fast_one_writer ctx).append ha2
  have hiter : Writes s (fun a => st a (ctx.h a - 1)) := by
    refine Writes.countdown (ctx.hh.sub (Counts.constant s 1)) st hinit ?_ fun a _ _ => by
      simp [st, encField_length]
    intro u src _ cur
    let ctx' := ctx.pull Sigma.fst src
    have hacc : Writes u (fun z => encField (fastInvIter (ctx.modulus z.1) (oneCoeffs (ctx.h z.1), a2 z.1) z.2.val).1) :=
      (cur.take ctx'.hh).eq fun z => by
        change ((encField _ ++ encField _).take (ctx.h z.1)) = _
        exact List.take_left' (encField_length _)
    have hsq : Writes u (fun z => encField (fastInvIter (ctx.modulus z.1) (oneCoeffs (ctx.h z.1), a2 z.1) z.2.val).2) :=
      (cur.drop ctx'.hh).eq fun z => by
        change ((encField _ ++ encField _).drop (ctx.h z.1)) = _
        exact List.drop_left' (encField_length _)
    exact (fast_multiply_writer ctx' hacc hsq).append (fast_multiply_writer ctx' hsq hsq)
  have hres : Writes s (fun a => encField (fastInvIter (ctx.modulus a) (oneCoeffs (ctx.h a), a2 a) (ctx.h a - 1)).1) :=
    (hiter.take ctx.hh).eq fun a => by simp only [st, List.take_left' (encField_length _)]
  refine (Writes.branch (hx.equalWord (Writes.zeros ctx.hh)) (fast_zero_writer ctx) hres).eq fun a => ?_
  unfold fastInv; dsimp only [a2]
  by_cases hz : coeffs (x a) = List.replicate (ctx.h a) false <;>
    simp [encField, hz, RingOps.ofBinary]

theorem lowEntry_writer {A : Type} {s : A → List Bool} {h j : A → Nat}
    (hh : Counts s h) (hj : Counts s j) :
    Writes s (fun a => encField (lowEntry (h a) (j a))) := by
  let st (a : A) (k : Nat) : List Bool :=
    frame (unary (j a / 2 ^ k)) (List.ofFn fun i : Fin k => (j a).testBit i.val)
  have hinit : Writes s (fun a => st a 0) := hj.unary.pair (Writes.fixed s []) |>.eq fun _ => by simp [st]
  have hcap : Counts s (fun a => (j a + 2) + (j a + 2) + h a + 2) :=
    (((hj.add (Counts.constant _ 2)).add (hj.add (Counts.constant _ 2))).add hh).add (Counts.constant _ 2)
  have hiter : Writes s (fun a => st a (h a)) := by
    refine Writes.boundedSteps hh hcap st hinit ?_ fun a k hk => by
      simp only [st, frame, List.length_append, unary_length, List.length_ofFn]
      have := Nat.div_le_self (j a) (2 ^ k); omega
    intro u src idx cur
    obtain ⟨uRem, bits⟩ := read_frame (s := u)
      (w := fun z => unary (j z.1 / 2 ^ z.2.val))
      (r := fun z => List.ofFn fun i : Fin z.2.val => (j z.1).testBit i.val) cur
    have hrem : Counts u (fun z => j z.1 / 2 ^ z.2.val) :=
      (uRem.map (stream indexOnes false)).eq fun z => by
        simpa using first_ones (j z.1 / 2 ^ z.2.val) []
    have hnext := hrem.div (Counts.constant u 2)
    have hbit := (hrem.mod (Counts.constant u 2)).equal (Counts.constant u 1)
    refine (hnext.unary.pair (bits.append hbit)).eq fun z => ?_
    change frame (unary (j z.1 / 2 ^ z.2.val / 2)) _ = frame (unary (j z.1 / 2 ^ (z.2.val + 1))) _
    refine congrArg₂ frame (congrArg unary (by rw [Nat.div_div_eq_div_mul, ← pow_succ])) ?_
    rw [List.ofFn_succ', List.concat_eq_append]
    congr 1; congr 1
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, Fin.val_last]
    have hm := Nat.mod_lt (j z.1 / 2 ^ z.2.val) (by decide : 0 < 2)
    interval_cases (j z.1 / 2 ^ z.2.val % 2) <;> rfl
  refine (read_frame (s := s) (w := fun a => unary (j a / 2 ^ h a))
    (r := fun a => List.ofFn fun i : Fin (h a) => (j a).testBit i.val) hiter).2.eq fun a => ?_
  simp [encField, coeffs, lowEntry]

end FastFieldWriters

end NPOracle.WeakList
