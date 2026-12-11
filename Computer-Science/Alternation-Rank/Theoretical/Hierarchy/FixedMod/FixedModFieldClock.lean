import Theoretical.Hierarchy.FixedMod.FixedModField
import Theoretical.Machines.BitOracle.BitBlockRows
import Theoretical.Hierarchy.Advice.UniformParityConstraints
import Theoretical.Hierarchy.Advice.UniformParitySetup

open scoped BigOperators

namespace NPOracle.FixedModField

open BitEmit LocalArithmetization AdaptiveSATBlocks RandomCutSampling FairSampling
  RawParityWitnessVerifierTM SATQueryCertificate
open BinaryResidue.Uniform (Readable GateRows)
open FixedModUniform (binaryValue_counts)

/-! ### Generic `BitEmit` combinators for encoding, search, and base-`p` sizing -/

theorem tests_pull {A B : Type} {s : A → List Bool} {t : B → List Bool} {f : A → Bool}
    (h : Tests s f) (u : B → A) (hu : Writes t (fun b => s (u b))) : Tests t (fun b => f (u b)) :=
  Writes.pull h u hu

theorem counts_min {A : Type} {s : A → List Bool} {m n : A → Nat}
    (hm : Counts s m) (hn : Counts s n) : Counts s (fun a => min (m a) (n a)) :=
  (Writes.branch (hm.le hn) hm hn).eq fun a => by
    by_cases h : m a ≤ n a
    · simp [h]
    · simp [h, Nat.le_of_not_ge h]

theorem counts_ite {A : Type} {s : A → List Bool} {p : A → Bool} {m n : A → Nat}
    (hp : Tests s p) (hm : Counts s m) (hn : Counts s n) :
    Counts s (fun a => if p a then m a else n a) :=
  (Writes.branch hp hm hn).eq fun a => by cases h : p a <;> simp [h]

theorem counts_decide_eq {A : Type} {s : A → List Bool} {P : A → Prop} [∀ a, Decidable (P a)]
    {m : A → Nat} (hp : Tests s (fun a => decide (P a)))
    (yes : Counts (fun a : Subtype P => s a.val) (fun a => m a.val))
    (no : Counts (fun a : {a // ¬P a} => s a.val) (fun a => m a.val)) : Counts s m :=
  Writes.decideCases hp yes no

def firstTrueIdx (n : Nat) (P : Fin n → Bool) : Nat :=
  ((List.finRange n).find? P).map Fin.val |>.getD n

private theorem leading_not_eq_idxOf (xs : List Bool) :
    (indexOnes.apply false (xs.map (!·))).length = xs.idxOf true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp only [List.map_cons, Bool.not_false, List.idxOf_cons_ne _ (by decide : false ≠ true)]
      have h : indexOnes.apply false (true :: xs.map (!·)) =
          true :: indexOnes.apply false (xs.map (!·)) := rfl
      rw [h, List.length_cons, ih]
    · simp only [List.map_cons, Bool.not_true, List.idxOf_cons_self]
      have h := first_ones 0 (xs.map (!·))
      change (indexOnes.apply false (false :: xs.map (!·))).length = 0
      rw [show indexOnes.apply false (false :: xs.map (!·)) = [] from h]; rfl

private theorem idxOf_ofFn_eq_firstTrue : ∀ (n : Nat) (P : Fin n → Bool),
    (List.ofFn P).idxOf true = firstTrueIdx n P
  | 0, _ => rfl
  | n + 1, P => by
    rw [List.ofFn_succ, firstTrueIdx, List.finRange_succ, List.find?_cons]
    cases h : P 0
    · simp only [List.idxOf_cons_ne _ (by decide : false ≠ true), List.find?_map,
        Option.map_map, Function.comp_def, Fin.val_succ]
      rw [idxOf_ofFn_eq_firstTrue n (fun i => P i.succ), firstTrueIdx]
      cases (List.finRange n).find? (fun i => P i.succ) <;> simp
    · simp [List.idxOf_cons_self]

theorem firstTrueIdx_counts {A : Type} {s : A → List Bool} {n : A → Nat}
    (hn : Counts s n) (P : ∀ a, Fin (n a) → Bool)
    (hP : Tests (rowInput s n) (fun z => P z.1 z.2)) :
    Counts s (fun a => firstTrueIdx (n a) (P a)) := by
  have hb := Writes.digits hn (fun a i => !P a i) hP.not
  refine hb.ones.same fun a => ?_
  have hm : List.ofFn (fun i => !P a i) = (List.ofFn (P a)).map (!·) := by
    rw [List.map_ofFn]; rfl
  rw [hm, leading_not_eq_idxOf, idxOf_ofFn_eq_firstTrue]

theorem firstTrueIdx_spec {n : Nat} (P : Fin n → Bool) :
    (firstTrueIdx n P < n ↔ ∃ i, P i = true) ∧
    (∀ h : firstTrueIdx n P < n,
      (List.finRange n).find? P = some ⟨firstTrueIdx n P, h⟩ ∧
      P ⟨firstTrueIdx n P, h⟩ = true) ∧
    (¬firstTrueIdx n P < n → (List.finRange n).find? P = none) := by
  cases hf : (List.finRange n).find? P with
  | none =>
    simp only [firstTrueIdx, hf, Option.map_none, Option.getD_none, lt_self_iff_false,
      false_iff, not_exists, IsEmpty.forall_iff, true_and]
    exact ⟨fun i => List.find?_eq_none.mp hf i (List.mem_finRange i), fun _ => trivial⟩
  | some k =>
    have heq : firstTrueIdx n P = k.val := by simp [firstTrueIdx, hf]
    have hpk := List.find?_some hf
    refine ⟨⟨fun _ => ⟨k, hpk⟩, fun _ => heq ▸ k.isLt⟩, fun _ => ?_, fun hn => (hn (heq ▸ k.isLt)).elim⟩
    have hfin : (⟨firstTrueIdx n P, heq ▸ k.isLt⟩ : Fin n) = k := Fin.ext heq
    exact ⟨by simp [heq], hfin.symm ▸ hpk⟩

theorem pow_prime_capped (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool}
    {k cap : A → Nat} (hk : Counts s k) (hcap : Counts s cap) :
    Counts s (fun a => min (cap a) (p ^ k a)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  let v (a : A) (i : Nat) := List.replicate (min (cap a) (p ^ i)) true
  refine Writes.boundedSteps hk hcap v ?_ ?_ (fun a i _ => by simp [v])
  · exact (counts_min hcap (Counts.constant s 1)).eq fun a => by simp [v]
  · intro u src _ old
    have hc : Counts u (fun z => cap z.1) := hcap.pull Sigma.fst src
    have hold : Counts u (fun z => min (cap z.1) (p ^ z.2.val)) := old
    refine (counts_min hc ((Counts.constant u p).mul hold)).eq fun z => ?_
    simp only [v, pow_succ']
    congr 1
    by_cases h : cap z.1 ≤ p ^ z.2.val
    · rw [min_eq_left h, min_eq_left (h.trans (Nat.le_mul_of_pos_left _ hp)),
        min_eq_left (Nat.le_mul_of_pos_left _ hp)]
    · rw [min_eq_right (Nat.le_of_not_ge h)]

theorem pow_prime_of_bound (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool}
    {k cap : A → Nat} (hk : Counts s k) (hcap : Counts s cap) (hle : ∀ a, p ^ k a ≤ cap a) :
    Counts s (fun a => p ^ k a) :=
  (pow_prime_capped p hk hcap).same fun a => min_eq_right (hle a)

theorem fieldWidth_counts (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool}
    {target : A → Nat} (ht : Counts s target) :
    Counts s (fun a => fieldWidth p (target a)) ∧
    Counts s (fun a => p ^ fieldWidth p (target a)) := by
  have hp : p.Prime := Fact.out
  let lim (a : A) := target a + 1
  let cap (a : A) := p * (target a + 1)
  have hlim : Counts s lim := ht.add (Counts.constant s 1)
  have hcap : Counts s cap := (Counts.constant s p).mul hlim
  have hpow := pow_prime_capped p ((Counts.column s lim).add (Counts.constant _ 1)) (hcap.row lim)
  let P (a : A) (i : Fin (lim a)) := decide (lim a ≤ min (cap a) (p ^ (i.val + 1)))
  have hft := firstTrueIdx_counts hlim P ((hlim.row lim).le hpow)
  have heq (a : A) : fieldWidth p (target a) = firstTrueIdx (lim a) (P a) + 1 := by
    have hP (i : Fin (lim a)) : P a i = true ↔ target a + 1 ≤ p ^ (i.val + 1) := by
      simp only [P, lim, cap, decide_eq_true_eq, le_min_iff,
        Nat.le_mul_of_pos_left _ hp.pos, true_and]
    have hclog {y : Nat} : Nat.clog p (target a + 1) ≤ y ↔ target a + 1 ≤ p ^ y :=
      Nat.clog_le_iff_le_pow hp.one_lt
    have hex : ∃ i : Fin (lim a), P a i = true := by
      let w := fieldWidth p (target a) - 1
      have hw : w < lim a := by
        unfold w fieldWidth lim
        have : Nat.clog p (target a + 1) ≤ target a + 1 :=
          hclog.mpr (Nat.lt_pow_self hp.one_lt).le
        by_cases hc : Nat.clog p (target a + 1) = 0 <;> omega
      refine ⟨⟨w, hw⟩, (hP _).mpr ?_⟩
      rw [show w + 1 = fieldWidth p (target a) by unfold w; have := fieldWidth_pos p (target a); omega]
      exact (fieldWidth_spec hp (target a)).1
    obtain ⟨hltF, hsomeF, _⟩ := firstTrueIdx_spec (P a)
    have hfl := hltF.mpr hex
    obtain ⟨hfind, hsat⟩ := hsomeF hfl
    have hge : fieldWidth p (target a) ≤ firstTrueIdx (lim a) (P a) + 1 := by
      unfold fieldWidth
      have := hclog.mpr ((hP _).mp hsat)
      dsimp only at this; omega
    have hle : firstTrueIdx (lim a) (P a) + 1 ≤ fieldWidth p (target a) := by
      have hfp := fieldWidth_pos p (target a)
      by_contra hnot
      have hgt : fieldWidth p (target a) - 1 < firstTrueIdx (lim a) (P a) := by omega
      let j : Fin (lim a) := ⟨fieldWidth p (target a) - 1, by omega⟩
      have hj : P a j = true := (hP j).mpr (by
        rw [show j.val + 1 = fieldWidth p (target a) by dsimp [j]; omega]
        exact (fieldWidth_spec hp (target a)).1)
      obtain ⟨i0, hi0, heqi, hbef⟩ := (List.find?_eq_some_iff_getElem.mp hfind).2
      have hval0 : i0 = firstTrueIdx (lim a) (P a) := by
        simpa [List.getElem_finRange] using congrArg Fin.val heqi
      have hbad := hbef (fieldWidth p (target a) - 1) (by rw [hval0]; exact hgt)
      simp only [List.getElem_finRange] at hbad
      change (!P a j) = true at hbad
      rw [hj] at hbad; cases hbad
    omega
  have hw : Counts s (fun a => fieldWidth p (target a)) :=
    (hft.add (Counts.constant s 1)).same fun a => (heq a).symm
  exact ⟨hw, pow_prime_of_bound p hw hcap fun a => (fieldWidth_spec hp (target a)).2⟩

/-! ### Encoding, indexing, and field operations in `𝔽_{p^h}` -/

theorem encodeCoeffs_length (p : Nat) {h : Nat} (v : Coeffs p h) :
    (encodeCoeffs p v).length = h * dBits p := by
  simp [encodeCoeffs, encodeDigit, List.length_flatMap]

theorem encodeDigit_injective (p : Nat) [Fact p.Prime] {a b : ZMod p}
    (h : encodeDigit p a = encodeDigit p b) : a = b := by
  have ht : binaryTranscript (dBits p) a.val = binaryTranscript (dBits p) b.val :=
    funext fun i => by
      have hi := congrArg (fun l => l[i.val]?) h
      simpa [encodeDigit, i.isLt] using hi
  rw [← decodeDigit_encodeDigit a, ← decodeDigit_encodeDigit b, ht]

theorem encodeCoeffs_getDigit (p : Nat) {h : Nat} (v : Coeffs p h) (i : Fin h) :
    ((encodeCoeffs p v).drop (i.val * dBits p)).take (dBits p) = encodeDigit p (v i) := by
  have aux : ∀ {α : Type} (b : Nat) (f : α → List Bool) (xs : List α) (k : Nat) (hk : k < xs.length),
      (∀ x, (f x).length = b) → ((xs.flatMap f).drop (k * b)).take b = f (xs[k]'hk) := by
    intro α b f xs
    induction xs with
    | nil => intro _ hk _; exact (Nat.not_lt_zero _ hk).elim
    | cons x xs ih =>
      intro k hk hlen
      cases k with
      | zero => simp [List.flatMap_cons, hlen x]
      | succ k =>
        rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
          List.drop_left' (hlen x)]
        exact ih k (Nat.lt_of_succ_lt_succ hk) hlen
  have := aux (dBits p) (fun j : Fin h => encodeDigit p (v j)) (List.finRange h) i.val
    (by simp) (fun _ => by simp [encodeDigit])
  simpa [encodeCoeffs] using this

theorem encodeCoeffs_injective (p : Nat) [Fact p.Prime] {h : Nat} {a b : Coeffs p h}
    (he : encodeCoeffs p a = encodeCoeffs p b) : a = b := funext fun i => by
  apply encodeDigit_injective p
  rw [← encodeCoeffs_getDigit p a i, ← encodeCoeffs_getDigit p b i, he]

section Ops
variable (p : Nat) [Fact p.Prime] {A : Type} {s : A → List Bool} {h : A → Nat}

omit [Fact p.Prime] in
theorem encodeDigit_writer {v : A → ZMod p} (hv : Counts s (fun a => (v a).val)) :
    Writes s (fun a => encodeDigit p (v a)) :=
  Writes.binary (Counts.constant s (dBits p)) (Counts.constant s (2 ^ dBits p)) hv

omit [Fact p.Prime] in
theorem encodeCoeffs_writer (hh : Counts s h) (v : ∀ a, Coeffs p (h a))
    (hv : Counts (rowInput s h) (fun z => (v z.1 z.2).val)) :
    Writes s (fun a => encodeCoeffs p (v a)) :=
  Writes.rows hh (fun a i => encodeDigit p (v a i)) (encodeDigit_writer p hv)

theorem coeffAt_counts (_hh : Counts s h) {v : ∀ a, Coeffs p (h a)}
    (hv : Writes s (fun a => encodeCoeffs p (v a)))
    (i : ∀ a, Fin (h a)) (hi : Counts s (fun a => (i a).val)) :
    Counts s (fun a => (v a (i a)).val) := by
  let slice := (hv.drop (hi.mul (Counts.constant s (dBits p)))).take (Counts.constant s (dBits p))
  have hsl : Writes s (fun a => List.ofFn (binaryTranscript (dBits p) (v a (i a)).val)) :=
    slice.eq fun a => encodeCoeffs_getDigit p (v a) (i a)
  have hbv := binaryValue_counts (Counts.constant s (dBits p)) (Counts.constant s (2 ^ dBits p))
    (fun a => binaryTranscript (dBits p) (v a (i a)).val) hsl
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have hle : p ≤ 2 ^ dBits p := Nat.le_pow_clog (by decide) p
  exact hbv.same fun a => by
    rw [binaryValue_encode, Nat.mod_eq_of_lt ((ZMod.val_lt (v a (i a))).trans_le hle)]

omit [Fact p.Prime] in
theorem decodeCoeffs_writer (hh : Counts s h) (x : ∀ a, Transcript (h a * dBits p))
    (hx : Writes s (fun a => List.ofFn (x a))) :
    Writes s (fun a => encodeCoeffs p (decodeCoeffs p (h a) (x a))) := by
  apply encodeCoeffs_writer p hh
  have hrow := Writes.subrow (m := fun z : Rows h => h z.1) (n := fun _ => dBits p)
    (Counts.constant _ (dBits p)) (hx.row h) Sigma.snd (Counts.column s h)
  have hbv := binaryValue_counts (Counts.constant _ (dBits p)) (Counts.constant _ (2 ^ dBits p))
    (fun z : Rows h => readTable (x z.1) z.2) hrow
  exact (hbv.mod (Counts.constant _ p)).same fun z => by
    simp [decodeCoeffs, decodeDigit, ZMod.val_natCast]

theorem equalCoeffs_tests {a b : ∀ x, Coeffs p (h x)}
    (ha : Writes s (fun x => encodeCoeffs p (a x)))
    (hb : Writes s (fun x => encodeCoeffs p (b x))) :
    Tests s (fun x => equalCoeffs (a x) (b x)) :=
  (ha.equalWord hb).same fun x => Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq, equalCoeffs_iff]
    exact ⟨encodeCoeffs_injective p, congrArg (encodeCoeffs p)⟩)

omit [Fact p.Prime] in
theorem zeroCoeffs_writer (hh : Counts s h) :
    Writes s (fun x => encodeCoeffs p (zeroCoeffs p (h x))) :=
  encodeCoeffs_writer p hh _ ((Counts.constant _ 0).same fun _ => by simp [zeroCoeffs])

omit [Fact p.Prime] in
theorem scalarCoeffs_writer (hh : Counts s h) {c : A → Nat} (hc : Counts s c) :
    Writes s (fun x => encodeCoeffs p (scalarCoeffs p (h x) (c x))) :=
  encodeCoeffs_writer p hh _
    ((counts_ite ((Counts.column s h).equal (Counts.constant _ 0))
      ((hc.row h).mod (Counts.constant _ p)) (Counts.constant _ 0)).same fun z => by
      by_cases h0 : z.2.val = 0 <;> simp [scalarCoeffs, h0, ZMod.val_natCast])

omit [Fact p.Prime] in
theorem oneCoeffs_writer (hh : Counts s h) :
    Writes s (fun x => encodeCoeffs p (oneCoeffs p (h x))) :=
  scalarCoeffs_writer p hh (Counts.constant s 1)

omit [Fact p.Prime] in
theorem bitCoeffs_writer (hh : Counts s h) {b : A → Bool} (hb : Tests s b) :
    Writes s (fun x => encodeCoeffs p (bitCoeffs p (h x) (b x))) :=
  (Writes.branch hb (oneCoeffs_writer p hh) (zeroCoeffs_writer p hh)).eq fun x => by
    cases b x <;> rfl

theorem indexToCoeffs_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x))
    {k : A → Nat} (hk : Counts s k) :
    Writes s (fun x => encodeCoeffs p (indexToCoeffs p (h x) (k x))) := by
  have hp : p.Prime := Fact.out
  apply encodeCoeffs_writer p hh
  have hpi := pow_prime_of_bound p (Counts.column s h) (hQ.row h)
    (fun z => Nat.pow_le_pow_right hp.pos z.2.isLt.le)
  exact (((hk.row h).div hpi).mod (Counts.constant _ p)).same fun z => by
    simp [indexToCoeffs, ZMod.val_natCast]

theorem add_writer (hh : Counts s h) {a b : ∀ x, Coeffs p (h x)}
    (ha : Writes s (fun x => encodeCoeffs p (a x)))
    (hb : Writes s (fun x => encodeCoeffs p (b x))) :
    Writes s (fun x => encodeCoeffs p (add (a x) (b x))) := by
  apply encodeCoeffs_writer p hh
  have ca := coeffAt_counts p (hh.row h) (ha.row h) Sigma.snd (Counts.column s h)
  have cb := coeffAt_counts p (hh.row h) (hb.row h) Sigma.snd (Counts.column s h)
  exact ((ca.add cb).mod (Counts.constant _ p)).same fun z => by simp [add, ZMod.val_add]

theorem sub_writer (hh : Counts s h) {a b : ∀ x, Coeffs p (h x)}
    (ha : Writes s (fun x => encodeCoeffs p (a x)))
    (hb : Writes s (fun x => encodeCoeffs p (b x))) :
    Writes s (fun x => encodeCoeffs p (sub (a x) (b x))) := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  apply encodeCoeffs_writer p hh
  have ca := coeffAt_counts p (hh.row h) (ha.row h) Sigma.snd (Counts.column s h)
  have cb := coeffAt_counts p (hh.row h) (hb.row h) Sigma.snd (Counts.column s h)
  refine (((ca.add (Counts.constant _ p)).sub cb).mod (Counts.constant _ p)).same fun z => ?_
  have hlt := ZMod.val_lt (b z.1 z.2)
  have hcast : (((a z.1 z.2).val + p - (b z.1 z.2).val : Nat) : ZMod p) =
      a z.1 z.2 - b z.1 z.2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← ZMod.val_natCast, hcast]; rfl

theorem lowerCoeff_counts (hh : Counts s h) {v : ∀ x, Coeffs p (h x)}
    (hv : Writes s (fun x => encodeCoeffs p (v x))) {k : A → Nat} (hk : Counts s k) :
    Counts s (fun x => (lowerCoeff (v x) (k x)).val) := by
  refine counts_decide_eq (hk.lt hh) ?_ ?_
  · refine (coeffAt_counts p (hh.reindex Subtype.val) (hv.reindex Subtype.val)
      (fun b => ⟨k b.1, b.2⟩) (hk.reindex Subtype.val)).same fun b => ?_
    simp [lowerCoeff, b.2]
  · exact (Counts.constant _ 0).same fun b => by simp [lowerCoeff, b.2]

theorem encodedCoeff_counts (hh : Counts s h) {v : ∀ x, Coeffs p (h x)}
    (hv : Writes s (fun x => encodeCoeffs p (v x))) {k : A → Nat} (hk : Counts s k) :
    Counts s (fun x => (encodedCoeff (v x) (k x)).val) := by
  have hp1 : 1 < p := (Fact.out (p := p.Prime)).one_lt
  refine counts_ite (hk.equal hh) (Counts.constant s 1) (lowerCoeff_counts p hh hv hk) |>.same fun x => ?_
  by_cases hlt : k x < h x
  · have hne : k x ≠ h x := hlt.ne
    simp [encodedCoeff, lowerCoeff, hlt, hne]
  · by_cases heq : k x = h x
    · have : NeZero p := ⟨by omega⟩
      simp [encodedCoeff, heq, ZMod.val_one]
    · simp [encodedCoeff, lowerCoeff, hlt, heq]

omit [Fact p.Prime] in
private def reduceIter {h0 : Nat} (m0 a0 b0 : Coeffs p h0) : Nat → Coeffs p (2 * h0)
  | 0 => fun i => prodCoeff a0 b0 i.val
  | k + 1 => fun i => cancelCoeff m0 (h0 - (k + 1)) (lowerCoeff (reduceIter m0 a0 b0 k)) i.val

theorem mul_writer (hh : Counts s h) {m a b : ∀ x, Coeffs p (h x)}
    (hm : Writes s (fun x => encodeCoeffs p (m x)))
    (ha : Writes s (fun x => encodeCoeffs p (a x)))
    (hb : Writes s (fun x => encodeCoeffs p (b x))) :
    Writes s (fun x => encodeCoeffs p (mul (m x) (a x) (b x))) := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  let h2 (x : A) := 2 * h x
  have hh2 : Counts s h2 := (Counts.constant s 2).mul hh
  have hinit : Writes s (fun x => encodeCoeffs p (reduceIter p (m x) (a x) (b x) 0)) := by
    apply encodeCoeffs_writer p hh2
    let r (z : Rows h2) := z.2.val + 1
    have hr : Counts (rowInput s h2) r := (Counts.column s h2).add (Counts.constant _ 1)
    have hsum : Counts (rowInput s h2)
        (fun z => ∑ j : Fin (r z),
          (lowerCoeff (a z.1) j.val).val * (lowerCoeff (b z.1) (z.2.val - j.val)).val) := by
      apply Counts.sum hr
      exact (lowerCoeff_counts p ((hh.row h2).row r) ((ha.row h2).row r) (Counts.column _ r)).mul
        (lowerCoeff_counts p ((hh.row h2).row r) ((hb.row h2).row r)
          (((Counts.column s h2).row r).sub (Counts.column _ r)))
    exact (hsum.mod (Counts.constant _ p)).same fun z => by
      simp [reduceIter, prodCoeff, r, ← ZMod.val_natCast, Nat.cast_sum, Nat.cast_mul]
  have hloop : Writes s (fun x => encodeCoeffs p (reduceIter p (m x) (a x) (b x) (h x))) := by
    refine Writes.countdown hh (fun x k => encodeCoeffs p (reduceIter p (m x) (a x) (b x) k)) hinit
      (fun u src hsh old => ?_) (fun x k _ => by simp [encodeCoeffs_length])
    let w2 (z : Rows h) := 2 * h z.1
    have hu : Counts u (fun z => h z.1) := hh.pull Sigma.fst src
    have hu2 : Counts u w2 := (Counts.constant u 2).mul hu
    have hmu := hm.pull Sigma.fst src
    apply encodeCoeffs_writer p hu2
    have hi : Counts (rowInput u w2) (fun z : Rows w2 => z.2.val) := Counts.column u w2
    have hcur := coeffAt_counts p (hu2.row w2) (old.row w2) (fun z : Rows w2 => z.2) hi
    have hlead := lowerCoeff_counts p (hu2.row w2) (old.row w2) ((hu.row w2).add (hsh.row w2))
    have hmc := counts_ite ((hsh.row w2).le hi)
      (encodedCoeff_counts p (hu.row w2) (hmu.row w2) (hi.sub (hsh.row w2))) (Counts.constant _ 0)
    have hprod := (hlead.mul hmc).mod (Counts.constant _ p)
    refine (((hcur.add (Counts.constant _ p)).sub hprod).mod (Counts.constant _ p)).same fun z => ?_
    have hmc_eq : (if h z.1.1 - (z.1.2.val + 1) ≤ z.2.val then
        (encodedCoeff (m z.1.1) (z.2.val - (h z.1.1 - (z.1.2.val + 1)))).val else 0) =
        (if h z.1.1 - (z.1.2.val + 1) ≤ z.2.val then
          encodedCoeff (m z.1.1) (z.2.val - (h z.1.1 - (z.1.2.val + 1))) else 0).val := by
      split <;> simp
    simp only [decide_eq_true_eq]
    rw [hmc_eq, ← ZMod.val_natCast,
      Nat.cast_sub (Nat.le_add_left_of_le (Nat.mod_lt _ (Fact.out (p := p.Prime)).pos).le),
      Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_mod,
      Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    congr 1
    dsimp only [reduceIter, cancelCoeff, lowerCoeff, w2]
    rw [dite_eq_left (show z.2.val < 2 * h z.1.1 from z.2.isLt)]
  refine (hloop.take (hh.mul (Counts.constant s (dBits p)))).eq fun x => ?_
  have hagree : ∀ (h0 : Nat) (m0 : Coeffs p h0) (st : Nat) (f g : Nat → ZMod p),
      st ≤ h0 → (∀ i < 2 * h0, f i = g i) → ∀ i < 2 * h0,
        reduceCoeffs m0 st f i = reduceCoeffs m0 st g i := by
    intro h0 m0 st
    induction st with
    | zero => intro f g _ hfg i hi; exact hfg i hi
    | succ st ih =>
      intro f g hst hfg i hi
      apply ih _ _ (by omega) _ i hi
      intro j hj
      simp only [cancelCoeff, hfg j hj, hfg (h0 + st) (by omega)]
  have hinv : ∀ k ≤ h x, ∀ i < 2 * h x,
      reduceCoeffs (m x) (h x - k) (lowerCoeff (reduceIter p (m x) (a x) (b x) k)) i =
      reduceCoeffs (m x) (h x) (prodCoeff (a x) (b x)) i := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      exact hagree (h x) (m x) (h x) _ _ le_rfl (fun j hj => by simp [lowerCoeff, hj, reduceIter]) i hi
    | succ k ih =>
      intro hk i hi
      rw [← ih (by omega) i hi, show h x - k = (h x - (k + 1)) + 1 by omega, reduceCoeffs]
      exact hagree (h x) (m x) (h x - (k + 1)) _ _ (by omega)
        (fun j hj => by simp [lowerCoeff, hj, reduceIter]) i hi
  have hres (i : Fin (h x)) : reduceIter p (m x) (a x) (b x) (h x) ⟨i.val, by omega⟩ =
      mul (m x) (a x) (b x) i := by
    have := hinv (h x) le_rfl i.val (by omega)
    simpa [Nat.sub_self, reduceCoeffs, lowerCoeff, show i.val < 2 * h x by omega, mul] using this
  apply List.ext_getElem
  · simp [encodeCoeffs_length, Nat.mul_le_mul_right, show h x ≤ 2 * h x by omega]
  · intro t _ht1 ht2
    rw [List.getElem_take]
    have hd0 : 0 < dBits p := Nat.clog_pos (by decide) (Fact.out (p := p.Prime)).one_lt
    have hdiv : t / dBits p < h x := by
      rw [encodeCoeffs_length] at ht2; exact Nat.div_lt_of_lt_mul (by linarith)
    have hmod : t % dBits p < dBits p := Nat.mod_lt t hd0
    have h1 := congrArg (fun l => l[t % dBits p]?)
      (encodeCoeffs_getDigit p (reduceIter p (m x) (a x) (b x) (h x)) ⟨t / dBits p, by omega⟩)
    have h2 := congrArg (fun l => l[t % dBits p]?)
      (encodeCoeffs_getDigit p (mul (m x) (a x) (b x)) ⟨t / dBits p, hdiv⟩)
    have hidx : t / dBits p * dBits p + t % dBits p = t := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod t (dBits p)
    have hres' := hres ⟨t / dBits p, hdiv⟩
    simp only [List.getElem?_take, List.getElem?_drop, hmod, ↓reduceIte, hidx] at h1 h2
    rw [hres'] at h1
    have he := h1.trans h2.symm
    have ht0 : t < (encodeCoeffs p (reduceIter p (m x) (a x) (b x) (h x))).length := by
      rw [encodeCoeffs_length] at ht2 ⊢; exact Nat.lt_of_lt_of_le ht2 (Nat.mul_le_mul_right _ (by omega))
    rw [List.getElem?_eq_getElem ht0, List.getElem?_eq_getElem ht2, Option.some.injEq] at he
    exact he

theorem findModulus_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x)) :
    Writes s (fun x => encodeCoeffs p (findModulus p (h x))) := by
  have hp : p.Prime := Fact.out
  let t (x : A) (k : Fin (p ^ h x)) := passesFactor p (indexToCoeffs p (h x) k.val)
  have ht : Tests (rowInput s (fun x => p ^ h x)) (fun z => t z.1 z.2) := by
    let Q (x : A) := p ^ h x
    let A1 := Rows Q
    let s1 := rowInput s Q
    have hh1 := hh.row Q
    have hQ1 := hQ.row Q
    have hv := indexToCoeffs_writer p hh1 hQ1 (Counts.column s Q)
    let r1 (z : A1) := h z.1 - 1
    refine (Tests.every (hh1.sub (Counts.constant s1 1))
      (fun (z : A1) (i : Fin (r1 z)) => decide (∀ ka : Fin (p ^ (i.val + 1)), ∀ kb : Fin (p ^ (h z.1 - (i.val + 1))),
        !matchesProd (indexToCoeffs p (h z.1) z.2.val)
          (indexToCoeffs p (i.val + 1) ka.val) (indexToCoeffs p (h z.1 - (i.val + 1)) kb.val)))
      ?_).same fun z => by simp [t, passesFactor, r1]
    let A2 := Rows r1
    let s2 := rowInput s1 r1
    have hh2 := hh1.row r1; have hQ2 := hQ1.row r1; have hv2 := hv.row r1
    have hda := (Counts.column s1 r1).add (Counts.constant s2 1)
    have hdb := hh2.sub hda
    let r2 (z : A2) := p ^ (z.2.val + 1)
    have hQa : Counts s2 r2 := pow_prime_of_bound p hda hQ2
      (fun z => Nat.pow_le_pow_right hp.pos (by have := z.2.isLt; dsimp [r1] at this; omega))
    have hQb := pow_prime_of_bound p hdb hQ2
      (fun z => Nat.pow_le_pow_right hp.pos (by omega))
    refine (Tests.every hQa (fun (z : A2) (ka : Fin (r2 z)) =>
      decide (∀ kb : Fin (p ^ (h z.1.1 - (z.2.val + 1))),
        !matchesProd (indexToCoeffs p (h z.1.1) z.1.2.val)
          (indexToCoeffs p (z.2.val + 1) ka.val)
          (indexToCoeffs p (h z.1.1 - (z.2.val + 1)) kb.val))) ?_).same fun z => by simp [r2]
    let A3 := Rows r2
    let s3 := rowInput s2 r2
    let r3 (z : A3) := p ^ (h z.1.1.1 - (z.1.2.val + 1))
    have hda3 := hda.row r2; have hdb3 := hdb.row r2; have hQa3 := hQa.row r2
    have hQb3 : Counts s3 r3 := hQb.row r2
    have hca := indexToCoeffs_writer p hda3 hQa3 (Counts.column s2 r2)
    refine (Tests.every hQb3 (fun (z : A3) (kb : Fin (r3 z)) =>
      !matchesProd (indexToCoeffs p (h z.1.1.1) z.1.1.2.val)
        (indexToCoeffs p (z.1.2.val + 1) z.2.val)
        (indexToCoeffs p (h z.1.1.1 - (z.1.2.val + 1)) kb.val)) ?_).same fun z => by simp [r3]
    let A4 := Rows r3
    let s4 := rowInput s3 r3
    let r4 (z : A4) := h z.1.1.1.1 + 1
    have hda4 := hda3.row r3; have hdb4 := hdb3.row r3; have hh4 := (hh2.row r2).row r3
    have hca4 := hca.row r3
    have hcb4 := indexToCoeffs_writer p hdb4 (hQb3.row r3) (Counts.column s3 r3)
    have hv4 := (hv2.row r2).row r3
    refine (Tests.every (hh4.add (Counts.constant s4 1)) (fun (z : A4) (k : Fin (r4 z)) =>
      decide (convCoeff (indexToCoeffs p (z.1.1.2.val + 1) z.1.2.val)
        (indexToCoeffs p (h z.1.1.1.1 - (z.1.1.2.val + 1)) z.2.val) k.val =
        encodedCoeff (indexToCoeffs p (h z.1.1.1.1) z.1.1.1.2.val) k.val)) ?_).not.same fun z => by
      simp [matchesProd, r4]
    let A5 := Rows r4
    let s5 := rowInput s4 r4
    let rk (z : A5) := z.2.val + 1
    have hsum : Counts s5 (fun z => ∑ j : Fin (rk z),
        (encodedCoeff (indexToCoeffs p (z.1.1.1.2.val + 1) z.1.1.2.val) j.val).val *
        (encodedCoeff (indexToCoeffs p (h z.1.1.1.1.1 - (z.1.1.1.2.val + 1)) z.1.2.val)
          (z.2.val - j.val)).val) :=
      Counts.sum ((Counts.column s4 r4).add (Counts.constant s5 1)) _
        ((encodedCoeff_counts p ((hda4.row r4).row rk) ((hca4.row r4).row rk) (Counts.column s5 rk)).mul
          (encodedCoeff_counts p ((hdb4.row r4).row rk) ((hcb4.row r4).row rk)
            (((Counts.column s4 r4).row rk).sub (Counts.column s5 rk))))
    have hconv : Counts s5 (fun z => (convCoeff
        (indexToCoeffs p (z.1.1.1.2.val + 1) z.1.1.2.val)
        (indexToCoeffs p (h z.1.1.1.1.1 - (z.1.1.1.2.val + 1)) z.1.2.val) z.2.val).val) :=
      (hsum.mod (Counts.constant s5 p)).same fun z => by
        simp [convCoeff, rk, ← ZMod.val_natCast, Nat.cast_sum, Nat.cast_mul]
    exact (hconv.equal (encodedCoeff_counts p (hh4.row r4) (hv4.row r4) (Counts.column s4 r4))).same
      fun z => Bool.eq_iff_iff.mpr (by
        rw [decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨fun h => ZMod.val_injective p h, congrArg ZMod.val⟩)
  have hidx := firstTrueIdx_counts hQ t ht
  have hk := counts_ite (hidx.lt hQ) hidx (Counts.constant s 0)
  refine (indexToCoeffs_writer p hh hQ hk).eq fun x => ?_
  unfold findModulus findModulusIdx
  obtain ⟨_, hsome, hnone⟩ := firstTrueIdx_spec (t x)
  by_cases hlt : firstTrueIdx (p ^ h x) (t x) < p ^ h x
  · have hs := (hsome hlt).1
    dsimp only [t] at hlt hs ⊢
    simp [hlt, hs]
  · have hn := hnone hlt
    dsimp only [t] at hlt hn ⊢
    simp [hlt, hn]

theorem inv_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x))
    {m a : ∀ x, Coeffs p (h x)}
    (hm : Writes s (fun x => encodeCoeffs p (m x)))
    (ha : Writes s (fun x => encodeCoeffs p (a x))) :
    Writes s (fun x => encodeCoeffs p (inv p (m x) (a x))) := by
  let t (x : A) (k : Fin (p ^ h x)) := mulEqOne (m x) (a x) (indexToCoeffs p (h x) k.val)
  have ht : Tests (rowInput s (fun x => p ^ h x)) (fun z => t z.1 z.2) :=
    equalCoeffs_tests p
      (mul_writer p (hh.row _) (hm.row _) (ha.row _)
        (indexToCoeffs_writer p (hh.row _) (hQ.row _) (Counts.column s _)))
      (oneCoeffs_writer p (hh.row _))
  have hidx := firstTrueIdx_counts hQ t ht
  have hk := counts_ite (hidx.lt hQ) hidx (Counts.constant s 0)
  refine (indexToCoeffs_writer p hh hQ hk).eq fun x => ?_
  unfold inv findInvIdx
  obtain ⟨_, hsome, hnone⟩ := firstTrueIdx_spec (t x)
  by_cases hlt : firstTrueIdx (p ^ h x) (t x) < p ^ h x
  · have hs := (hsome hlt).1
    dsimp only [t] at hlt hs ⊢
    simp [hlt, hs]
  · have hn := hnone hlt
    dsimp only [t] at hlt hn ⊢
    simp [hlt, hn]
    congr 1; funext i; simp [indexToCoeffs, zeroCoeffs]

omit [Fact p.Prime] in
theorem foldCodes_ofFn (hh : Counts s h) {k : A → Nat} (hk : Counts s k)
    (op : ∀ {h0 : Nat}, Coeffs p h0 → Coeffs p h0 → Coeffs p h0)
    (init : ∀ h0 : Nat, Coeffs p h0)
    (hop : ∀ {B : Type} {t : B → List Bool} {hb : B → Nat} (_hhb : Counts t hb)
      {u v : ∀ b, Coeffs p (hb b)},
      Writes t (fun b => encodeCoeffs p (u b)) → Writes t (fun b => encodeCoeffs p (v b)) →
      Writes t (fun b => encodeCoeffs p (op (u b) (v b))))
    (hinit : ∀ {B : Type} {t : B → List Bool} {hb : B → Nat},
      Counts t hb → Writes t (fun b => encodeCoeffs p (init (hb b))))
    (f : ∀ x, Fin (k x) → Coeffs p (h x))
    (hf : Writes (rowInput s k) (fun z => encodeCoeffs p (f z.1 z.2))) :
    Writes s (fun x => encodeCoeffs p ((List.ofFn (f x)).foldr op (init (h x)))) := by
  let st (x : A) (i : Nat) := ((List.ofFn (f x)).drop (k x - i)).foldr op (init (h x))
  have hloop : Writes s (fun x => encodeCoeffs p (st x (k x))) := by
    refine Writes.countdown hk (fun x i => encodeCoeffs p (st x i))
      ((hinit hh).eq fun x => by
        simp only [st, Nat.sub_zero,
          List.drop_of_length_le (show (List.ofFn (f x)).length ≤ k x by simp), List.foldr_nil])
      (fun u src hj old => ?_)
      (fun x i _ => by simp [encodeCoeffs_length])
    have hu := hh.pull Sigma.fst src
    have hcur : Writes u (fun z => encodeCoeffs p
        (f z.1 ⟨k z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩)) :=
      hf.pull (fun z : Rows k => ⟨z.1, ⟨k z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩⟩)
        (hj.unary.append src)
    refine (hop hu hcur old).eq fun z => ?_
    have hlt : k z.1 - (z.2.val + 1) < (List.ofFn (f z.1)).length := by
      have := z.2.isLt; simp; omega
    simp only [st, List.drop_eq_getElem_cons hlt, List.foldr_cons, List.getElem_ofFn,
      show k z.1 - (z.2.val + 1) + 1 = k z.1 - z.2.val by have := z.2.isLt; omega]
  exact hloop.eq fun x => by simp [st]

theorem sumCodes_ofFn (hh : Counts s h) {k : A → Nat} (hk : Counts s k)
    (f : ∀ x, Fin (k x) → Coeffs p (h x))
    (hf : Writes (rowInput s k) (fun z => encodeCoeffs p (f z.1 z.2))) :
    Writes s (fun x => encodeCoeffs p (sumCodes p (h x) (List.ofFn (f x)))) :=
  foldCodes_ofFn p hh hk add (zeroCoeffs p) (add_writer p) (zeroCoeffs_writer p) f hf

theorem prodCodes_ofFn (hh : Counts s h) {k : A → Nat} (hk : Counts s k)
    {m : ∀ x, Coeffs p (h x)} (hm : Writes s (fun x => encodeCoeffs p (m x)))
    (f : ∀ x, Fin (k x) → Coeffs p (h x))
    (hf : Writes (rowInput s k) (fun z => encodeCoeffs p (f z.1 z.2))) :
    Writes s (fun x => encodeCoeffs p (prodCodes p (h x) (m x) (List.ofFn (f x)))) := by
  let st (x : A) (i : Nat) := ((List.ofFn (f x)).drop (k x - i)).foldr (mul (m x)) (oneCoeffs p (h x))
  refine (Writes.countdown hk (fun x i => encodeCoeffs p (st x i))
    ((oneCoeffs_writer p hh).eq fun x => by
      simp only [st, Nat.sub_zero,
        List.drop_of_length_le (show (List.ofFn (f x)).length ≤ k x by simp), List.foldr_nil])
    (fun u src hj old => ?_)
    (fun x i _ => by simp [encodeCoeffs_length])).eq fun x => by simp [st, prodCodes]
  have hcur : Writes u (fun z => encodeCoeffs p
      (f z.1 ⟨k z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩)) :=
    hf.pull (fun z : Rows k => ⟨z.1, ⟨k z.1 - (z.2.val + 1), by have := z.2.isLt; omega⟩⟩)
      (hj.unary.append src)
  refine (mul_writer p (hh.pull Sigma.fst src) (hm.pull Sigma.fst src) hcur old).eq fun z => ?_
  have hlt : k z.1 - (z.2.val + 1) < (List.ofFn (f z.1)).length := by
    have := z.2.isLt; simp; omega
  simp only [st, List.drop_eq_getElem_cons hlt, List.foldr_cons, List.getElem_ofFn,
    show k z.1 - (z.2.val + 1) + 1 = k z.1 - z.2.val by have := z.2.isLt; omega]

theorem interpVal_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x))
    {d : A → Nat} (hd : Counts s d) {m pt : ∀ x, Coeffs p (h x)}
    (hm : Writes s (fun x => encodeCoeffs p (m x)))
    {nodes samples : ∀ x, Fin (d x + 1) → Coeffs p (h x)}
    (hn : Writes (rowInput s (fun x => d x + 1)) (fun z => encodeCoeffs p (nodes z.1 z.2)))
    (hs : Writes (rowInput s (fun x => d x + 1)) (fun z => encodeCoeffs p (samples z.1 z.2)))
    (hpt : Writes s (fun x => encodeCoeffs p (pt x))) :
    Writes s (fun x => encodeCoeffs p (interpVal p (m x) (nodes x) (samples x) (pt x))) := by
  let d1 (x : A) := d x + 1
  have hd1 := hd.add (Counts.constant s 1)
  apply sumCodes_ofFn p hh hd1
  apply mul_writer p (hh.row d1) (hm.row d1) hs
  apply prodCodes_ofFn p (hh.row d1) (hd1.row d1) (hm.row d1)
  let d2 (z : Rows d1) := d1 z.1
  let s2 := rowInput (rowInput s d1) d2
  have hh2 := (hh.row d1).row d2; have hQ2 := (hQ.row d1).row d2; have hm2 := (hm.row d1).row d2
  have hi := (Counts.column s d1).row d2
  have hj := Counts.column (rowInput s d1) d2
  have hsrc2 : Writes s2 (fun z => s z.1.1) := ((Writes.input s).row d1).row d2
  have hni : Writes s2 (fun z => encodeCoeffs p (nodes z.1.1 z.1.2)) := hn.row d2
  have hnj : Writes s2 (fun z => encodeCoeffs p (nodes z.1.1 z.2)) :=
    hn.pull (fun z : Rows d2 => ⟨z.1.1, z.2⟩) (hj.unary.append hsrc2)
  have hterm := mul_writer p hh2 hm2
    (inv_writer p hh2 hQ2 hm2 (sub_writer p hh2 hni hnj))
    (sub_writer p hh2 ((hpt.row d1).row d2) hnj)
  exact (Writes.branch (hj.equal hi) (oneCoeffs_writer p hh2) hterm).eq fun z => by
    by_cases he : z.2 = z.1.2
    · simp [he]
    · simp [he, show z.2.val ≠ z.1.2.val from fun h => he (Fin.ext h)]

/-! ### Arithmetized trace, sum-check, and rejection-sampling writers -/

private theorem fixed_sumBool {B : Type} {t : B → List Bool} {hb : B → Nat}
    (hhb : Counts t hb) : ∀ (k : Nat) (f : ∀ b, (Fin k → Bool) → Coeffs p (hb b)),
    (∀ u, Writes t (fun b => encodeCoeffs p (f b u))) →
    Writes t (fun b => encodeCoeffs p (sumBoolCodes p (hb b) k (f b)))
  | 0, _, hf => hf Fin.elim0
  | k + 1, f, hf =>
    add_writer p hhb
      (fixed_sumBool hhb k (fun b u => f b (Fin.cons false u)) (fun _ => hf _))
      (fixed_sumBool hhb k (fun b u => f b (Fin.cons true u)) (fun _ => hf _))

private theorem fixed_local {B : Type} {t : B → List Bool} {hb : B → Nat}
    (hhb : Counts t hb) {m : ∀ b, Coeffs p (hb b)} (hm : Writes t (fun b => encodeCoeffs p (m b)))
    {k : Nat} (valid : B → (Fin k → Bool) → Bool) (hv : ∀ u, Tests t (fun b => valid b u))
    (args : ∀ b, Fin k → Coeffs p (hb b)) (ha : ∀ i, Writes t (fun b => encodeCoeffs p (args b i))) :
    Writes t (fun b => encodeCoeffs p (localValCode (m b) (valid b) (args b))) := by
  apply fixed_sumBool p hhb k
  intro u
  have hprod : ∀ (js : List (Fin k)), Writes t (fun b => encodeCoeffs p
      (prodCodes p (hb b) (m b) (js.map fun i => if u i then args b i else sub (oneCoeffs p (hb b)) (args b i)))) := by
    intro js
    induction js with
    | nil => exact oneCoeffs_writer p hhb
    | cons i js ih =>
      have hi : Writes t (fun b => encodeCoeffs p
          (if u i then args b i else sub (oneCoeffs p (hb b)) (args b i))) := by
        cases u i
        · exact sub_writer p hhb (oneCoeffs_writer p hhb) (ha i)
        · exact ha i
      exact mul_writer p hhb hm hi ih
  exact (Writes.branch (hv u) (hprod (List.finRange k)) (zeroCoeffs_writer p hhb)).eq fun b => by
    rw [List.ofFn_eq_map]; cases valid b u <;> rfl

theorem traceCode_writer (hh : Counts s h) {m : ∀ x, Coeffs p (h x)}
    (hm : Writes s (fun x => encodeCoeffs p (m x)))
    {cs : A → List Constraint} (hcs : GateRows s cs)
    {xlen : A → Nat} (hxlen : Counts s xlen)
    (xs : ∀ x, Fin (xlen x) → Coeffs p (h x))
    (hxs : Writes (rowInput s xlen) (fun z => encodeCoeffs p (xs z.1 z.2))) :
    Writes s (fun x => encodeCoeffs p (traceCode (m x) (cs x) (List.ofFn (xs x)))) := by
  refine (prodCodes_ofFn p hh hcs.length hm
    (fun x i => gateValCode (m x) ((cs x).get i) (List.ofFn (xs x))) ?_).eq fun x => by
    rw [traceCode]
    congr 2
    conv_rhs => rw [← List.ofFn_get (cs x)]
    rw [List.map_ofFn]; rfl
  let A1 := Rows (fun x => (cs x).length)
  let s1 := rowInput s (fun x => (cs x).length)
  have readAt : ∀ {B : Type} {t : B → List Bool} (u : B → A1) (hu : Writes t (fun b => s1 (u b)))
      {w : B → Nat} (hw : Counts t w),
      Writes t (fun b => encodeCoeffs p
        ((List.ofFn (xs (u b).1))[w b]?.getD (zeroCoeffs p (h (u b).1)))) := by
    intro B t u hu w hw
    have hsrc : Writes t (fun b => s (u b).1) := ((Writes.input s).row (fun x => (cs x).length)).pull u hu
    refine Writes.decideCases (hw.lt (hxlen.pull (fun b => (u b).1) hsrc)) ?_ ?_
    · have hw' : Counts (fun b : {b // w b < xlen (u b).1} => t b.1) (fun b => w b.1) :=
        hw.reindex Subtype.val
      refine (hxs.pull (fun b : {b // w b < xlen (u b).1} => ⟨(u b.1).1, ⟨w b.1, b.2⟩⟩)
        (hw'.unary.append (hsrc.reindex Subtype.val))).eq fun b => by
        simp [b.2]
    · exact (zeroCoeffs_writer p ((hh.pull (fun b => (u b).1) hsrc).reindex Subtype.val)).eq fun b => by
        simp [b.2]
  have aux : ∀ (k : Nat) {B : Type} {t : B → List Bool} (u : B → A1)
      (hu : Writes t (fun b => s1 (u b))) (hbnd : ∀ b, ((cs (u b).1).get (u b).2).arity ≤ k),
      Writes t (fun b => encodeCoeffs p
        (gateValCode (m (u b).1) ((cs (u b).1).get (u b).2) (List.ofFn (xs (u b).1)))) := by
    intro k
    induction k with
    | zero =>
      intro B t u hu hbnd
      refine (fixed_local p ((hh.row _).pull u hu) ((hm.row _).pull u hu) (k := 0)
        (fun b _ => ((cs (u b).1).get (u b).2).valid (fun _ => false))
        (fun _ => tests_pull (hcs.read.valid (fun _ => false)) u hu)
        (fun _ i => i.elim0) (fun i => i.elim0)).eq fun b => by
        have h0 : ((cs (u b).1).get (u b).2).arity = 0 := Nat.eq_zero_of_le_zero (hbnd b)
        generalize (cs (u b).1).get (u b).2 = c at h0 ⊢
        cases c with
        | mk ar wr vl =>
          subst h0
          simp only [gateValCode, localValCode, sumBoolCodes, List.ofFn_zero]
          rw [show (fun _ : Fin 0 => false) = Fin.elim0 from funext fun i => i.elim0]
    | succ k ih =>
      intro B t u hu hbnd
      let hc := hcs.read.pull u hu
      refine Writes.decideCases (hc.arity.equal (Counts.constant t (k + 1))) ?_ ?_
      · let B1 := {b : B // ((cs (u b).1).get (u b).2).arity = k + 1}
        let u1 (b : B1) := u b.1
        have hu1 : Writes (fun b : B1 => t b.1) (fun b => s1 (u1 b)) := hu.reindex Subtype.val
        let hc1 := hcs.read.pull u1 hu1
        have hgate {h0 : Nat} (m0 : Coeffs p h0) (xs0 : List (Coeffs p h0)) (c : Constraint)
            (he : c.arity = k + 1) :
            localValCode m0 (fun v => c.valid (fun i => v (Fin.cast he i)))
              (fun i => xs0[c.wire (Fin.cast he.symm i)]?.getD (zeroCoeffs p h0)) =
            gateValCode m0 c xs0 := by
          cases c with | mk ar wr vl => cases he; rfl
        refine (fixed_local p ((hh.row _).pull u1 hu1) ((hm.row _).pull u1 hu1) (k := k + 1)
          (fun b v => ((cs (u1 b).1).get (u1 b).2).valid (fun i => v (Fin.cast b.2 i)))
          (fun v => (hc1.valid (fun i => if hi : i < k + 1 then v ⟨i, hi⟩ else false)).same fun b => by
            congr 1; funext i
            rw [dite_eq_left (show i.val < k + 1 by rw [← b.2]; exact i.isLt)]; rfl)
          (fun b i => (List.ofFn (xs (u1 b).1))[((cs (u1 b).1).get (u1 b).2).wire (Fin.cast b.2.symm i)]?.getD
            (zeroCoeffs p (h (u1 b).1)))
          (fun i => readAt u1 hu1 ((hc1.wire i.val).same fun b => by
            rw [dite_eq_left (show i.val < ((cs (u1 b).1).get (u1 b).2).arity by rw [b.2]; exact i.isLt)]
            rfl))).eq fun b => congrArg (encodeCoeffs p) (hgate _ _ _ b.2)
      · exact ih (B := {b : B // ((cs (u b).1).get (u b).2).arity ≠ k + 1})
          (fun b => u b.1) (hu.reindex Subtype.val)
          (fun b => by have := hbnd b.1; have := b.2; omega)
  exact aux 3 id (Writes.input s1) (fun z => hcs.bound z.1 _ (List.get_mem _ _))

omit [Fact p.Prime] in
theorem checkEdges_eq_all {h0 r : Nat} (es : Fin r → Edge p h0) (claim last : Coeffs p h0) :
    checkEdges (List.ofFn es) claim last = true ↔
      (∀ i : Fin r, (es i).incoming = if _hi : i.val = 0 then claim else (es ⟨i.val - 1, by omega⟩).outgoing) ∧
      (if hr : r = 0 then claim else (es ⟨r - 1, by omega⟩).outgoing) = last := by
  induction r generalizing claim with
  | zero => simp [checkEdges, equalCoeffs_iff]
  | succ r ih =>
    have hcons (e : Edge p h0) (xs : List (Edge p h0)) (x : Coeffs p h0) :
        checkEdges (e :: xs) x last = (equalCoeffs e.incoming x && checkEdges xs e.outgoing last) := by
      have hf : ∀ (ys : List (Edge p h0)) (fl : Bool) (y : Coeffs p h0),
          ((ys.foldl advanceEdge (fl, y)).1 && equalCoeffs (ys.foldl advanceEdge (fl, y)).2 last) =
            (fl && checkEdges ys y last) := by
        intro ys; induction ys with
        | nil => intro _ _; simp [checkEdges]
        | cons u us ihu =>
          intro fl y; rw [List.foldl_cons, advanceEdge, ihu]; dsimp only
          conv_rhs => rw [checkEdges, List.foldl_cons, advanceEdge]
          rw [Bool.true_and, ihu, Bool.and_assoc]
      rw [checkEdges, List.foldl_cons, advanceEdge, Bool.true_and, hf]
    rw [List.ofFn_succ, hcons, Bool.and_eq_true, equalCoeffs_iff, ih]
    constructor
    · rintro ⟨h0', hall, hlast⟩
      constructor
      · intro i
        refine Fin.cases (by simpa using h0') (fun j => ?_) i
        have hj := hall j
        by_cases j0 : j.val = 0
        · simp only [j0, ↓reduceDIte] at hj
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel]
          exact hj.trans (by congr 2; ext; simp [j0])
        · simp only [j0, ↓reduceDIte] at hj
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel]
          exact hj.trans (by congr 2; ext; simp; omega)
      · cases r
        · simpa using hlast
        · simpa using hlast
    · rintro ⟨hall, hlast⟩
      refine ⟨by simpa using hall 0, fun j => ?_, ?_⟩
      · have hj := hall j.succ
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hj
        by_cases j0 : j.val = 0
        · simp only [j0, ↓reduceDIte]
          exact hj.trans (by congr 2; ext; simp [j0])
        · simp only [j0, ↓reduceDIte]
          exact hj.trans (by congr 2; ext; simp; omega)
      · cases r <;> simpa using hlast

theorem verifySumCheck_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x))
    {m claim : ∀ x, Coeffs p (h x)} (hm : Writes s (fun x => encodeCoeffs p (m x)))
    {cs : A → List Constraint} (hcs : GateRows s cs)
    {nodes : ∀ x, Fin (degreeBound (cs x) + 1) → Coeffs p (h x)}
    (hnodes : Writes (rowInput s (fun x => degreeBound (cs x) + 1)) (fun z => encodeCoeffs p (nodes z.1 z.2)))
    {hl r : A → Nat} (hhl : Counts s hl) (hr : Counts s r)
    {hist : ∀ x, Fin (hl x) → Coeffs p (h x)}
    (hhist : Writes (rowInput s hl) (fun z => encodeCoeffs p (hist z.1 z.2)))
    {tape : ∀ x, Fin (r x) → Coeffs p (h x)}
    (htape : Writes (rowInput s r) (fun z => encodeCoeffs p (tape z.1 z.2)))
    {samples : ∀ x, Fin (r x) → Fin (degreeBound (cs x) + 1) → Coeffs p (h x)}
    (hsamp : Writes (rowInput (rowInput s r) (fun z => degreeBound (cs z.1) + 1))
      (fun z => encodeCoeffs p (samples z.1.1 z.1.2 z.2)))
    (hclaim : Writes s (fun x => encodeCoeffs p (claim x))) :
    Tests s (fun x => verifySumCheck p (m x) (cs x) (nodes x) (List.ofFn (hist x))
      (tape x) (samples x) (claim x)) := by
  have hd := hcs.degree
  have hd1 := hd.add (Counts.constant s 1)
  have hsrcR : Writes (rowInput s r) (fun z => s z.1) := (Writes.input s).row r
  let dr (z : Rows r) := degreeBound (cs z.1) + 1
  have hnodesR : Writes (rowInput (rowInput s r) dr)
      (fun z => encodeCoeffs p (nodes z.1.1 z.2)) :=
    hnodes.pull (fun z : Rows dr => ⟨z.1.1, z.2⟩) ((Counts.column _ dr).unary.append (hsrcR.row dr))
  have hinc : Writes (rowInput s r) (fun z => encodeCoeffs p
      (mkEdge p (m z.1) (nodes z.1) (samples z.1 z.2) (tape z.1 z.2)).incoming) :=
    add_writer p (hh.row r)
      (interpVal_writer p (hh.row r) (hQ.row r) (hd.row r) (hm.row r) hnodesR hsamp (zeroCoeffs_writer p (hh.row r)))
      (interpVal_writer p (hh.row r) (hQ.row r) (hd.row r) (hm.row r) hnodesR hsamp (oneCoeffs_writer p (hh.row r)))
  have hout : Writes (rowInput s r) (fun z => encodeCoeffs p
      (mkEdge p (m z.1) (nodes z.1) (samples z.1 z.2) (tape z.1 z.2)).outgoing) :=
    interpVal_writer p (hh.row r) (hQ.row r) (hd.row r) (hm.row r) hnodesR hsamp htape
  have hprev : Writes (rowInput s r) (fun z => encodeCoeffs p
      (if hi : z.2.val = 0 then claim z.1
       else (mkEdge p (m z.1) (nodes z.1) (samples z.1 ⟨z.2.val - 1, by omega⟩)
         (tape z.1 ⟨z.2.val - 1, by omega⟩)).outgoing)) := by
    refine Writes.decideCases ((Counts.column s r).equal (Counts.constant _ 0))
      ((hclaim.row r).reindex Subtype.val |>.eq fun b => by simp [b.2]) ?_
    have hcol : Counts (fun b : {z : Rows r // z.2.val ≠ 0} => rowInput s r b.1)
        (fun b => b.1.2.val) := (Counts.column s r).reindex Subtype.val
    refine (hout.pull (fun b : {z : Rows r // z.2.val ≠ 0} => ⟨b.1.1, ⟨b.1.2.val - 1, by omega⟩⟩)
      ((hcol.sub (Counts.constant _ 1)).unary.append
        (hsrcR.reindex Subtype.val))).eq fun b => by simp [b.2]
  have hall := Tests.every hr (fun x (i : Fin (r x)) =>
      equalCoeffs (mkEdge p (m x) (nodes x) (samples x i) (tape x i)).incoming
        (if hi : i.val = 0 then claim x
         else (mkEdge p (m x) (nodes x) (samples x ⟨i.val - 1, by omega⟩)
           (tape x ⟨i.val - 1, by omega⟩)).outgoing))
    (equalCoeffs_tests p hinc hprev)
  have hlastE : Writes s (fun x => encodeCoeffs p
      (if h0 : r x = 0 then claim x
       else (mkEdge p (m x) (nodes x) (samples x ⟨r x - 1, by omega⟩)
         (tape x ⟨r x - 1, by omega⟩)).outgoing)) := by
    refine Writes.decideCases (hr.equal (Counts.constant s 0))
      (hclaim.reindex Subtype.val |>.eq fun b => by simp [b.2]) ?_
    have hr' : Counts (fun b : {x // r x ≠ 0} => s b.1) (fun b => r b.1) := hr.reindex Subtype.val
    refine (hout.pull (fun b : {x // r x ≠ 0} => ⟨b.1, ⟨r b.1 - 1, by omega⟩⟩)
      ((hr'.sub (Counts.constant _ 1)).unary.append
        ((Writes.input s).reindex Subtype.val))).eq fun b => by simp [b.2]
  let hrSum (x : A) := hl x + r x
  let xs (x : A) (i : Fin (hrSum x)) : Coeffs p (h x) :=
    if hi : i.val < hl x then hist x ⟨i.val, hi⟩
    else tape x ⟨i.val - hl x, by have := i.isLt; dsimp [hrSum] at this; omega⟩
  have hxs : Writes (rowInput s hrSum) (fun z => encodeCoeffs p (xs z.1 z.2)) := by
    have hsrcA := (Writes.input s).row hrSum
    refine Writes.decideCases ((Counts.column s hrSum).lt (hhl.row hrSum)) ?_ ?_
    · have hc' : Counts (fun b : {z : Rows hrSum // z.2.val < hl z.1} => rowInput s hrSum b.1)
          (fun b => b.1.2.val) := (Counts.column s hrSum).reindex Subtype.val
      refine (hhist.pull (fun b : {z : Rows hrSum // z.2.val < hl z.1} => ⟨b.1.1, ⟨b.1.2.val, b.2⟩⟩)
        (hc'.unary.append (hsrcA.reindex Subtype.val))).eq
        fun b => by simp [xs, b.2]
    · have hc' : Counts (fun b : {z : Rows hrSum // ¬z.2.val < hl z.1} => rowInput s hrSum b.1)
          (fun b => b.1.2.val) := (Counts.column s hrSum).reindex Subtype.val
      have hl' : Counts (fun b : {z : Rows hrSum // ¬z.2.val < hl z.1} => rowInput s hrSum b.1)
          (fun b => hl b.1.1) := (hhl.row hrSum).reindex Subtype.val
      refine (htape.pull (fun b : {z : Rows hrSum // ¬z.2.val < hl z.1} =>
          ⟨b.1.1, ⟨b.1.2.val - hl b.1.1, by have := b.1.2.isLt; dsimp [hrSum] at this; omega⟩⟩)
        ((hc'.sub hl').unary.append
          (hsrcA.reindex Subtype.val))).eq fun b => by simp [xs, b.2]
  have htr : Writes s (fun x => encodeCoeffs p
      (traceCode (m x) (cs x) (List.ofFn (hist x) ++ List.ofFn (tape x)))) :=
    (traceCode_writer p hh hm hcs (hhl.add hr) xs hxs).eq fun x => by
      congr 2; apply List.ext_getElem?
      intro i; rw [List.getElem?_append, List.getElem?_ofFn, List.getElem?_ofFn, List.getElem?_ofFn]
      by_cases hi : i < hl x
      · simp [xs, hi, show i < hl x + r x by omega]
      · by_cases hj : i - hl x < r x <;> simp [xs, hi, hj, show i < hl x + r x ↔ i - hl x < r x by omega]
  refine (hall.and (equalCoeffs_tests p hlastE htr)).same fun x => Bool.eq_iff_iff.mpr ?_
  rw [Bool.and_eq_true, decide_eq_true_eq, equalCoeffs_iff, verifySumCheck, checkEdges_eq_all]
  simp only [equalCoeffs_iff]

theorem affinePoint_writer (hh : Counts s h) {n : A → Nat} (_hn : Counts s n)
    {m t : ∀ x, Coeffs p (h x)} (hm : Writes s (fun x => encodeCoeffs p (m x)))
    (x : ∀ a, Transcript (n a)) (hx : Writes s (fun a => List.ofFn (x a)))
    (ht : Writes s (fun a => encodeCoeffs p (t a)))
    (dir : ∀ a, Fin (n a) → Coeffs p (h a))
    (hdir : Writes (rowInput s n) (fun z => encodeCoeffs p (dir z.1 z.2))) :
    Writes (rowInput s n) (fun z => encodeCoeffs p (affinePoint (m z.1) (x z.1) (t z.1) (dir z.1) z.2)) :=
  add_writer p (hh.row n)
    (bitCoeffs_writer p (hh.row n) (Tests.digit (hx.row n) Sigma.snd (Counts.column s n)))
    (mul_writer p (hh.row n) (hm.row n) (ht.row n) hdir)

private theorem first_block_eq {Q t b : Nat} (hfit : Q ≤ 2 ^ b) (xs : Fin t → Transcript b) :
    let blk := binaryBlock (d := Q) (r := 2 ^ b - Q) (Nat.add_sub_of_le hfit)
    (first (fun i => blk (xs i))).map Fin.val =
      ((List.finRange t).find? (fun i => decide (binaryValue (xs i) < Q))).map
        (fun i => binaryValue (xs i)) := by
  intro blk
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [first, List.finRange_succ, List.find?_cons]
    by_cases hlt : binaryValue (xs 0) < Q
    · simp [blk, binaryBlock, hlt]
    · have hblk : blk (xs 0) = Sum.inr ⟨binaryValue (xs 0) - Q, by
          have := binary_bound (xs 0); omega⟩ := by simp [blk, binaryBlock, hlt]
      rw [hblk]
      simp only [decide_eq_false hlt, List.find?_map, Option.map_map, Function.comp_def, Fin.tail_def]
      exact ih (fun i => xs i.succ)

theorem sampleIndex_counts (hQ : Counts s (fun x => p ^ h x))
    {t : A → Nat} (ht : Counts s t)
    (coins : ∀ x, Transcript (t x * sampleBits p (h x)))
    (hc : Writes s (fun x => List.ofFn (coins x))) :
    Tests s (fun x => (sampleAttempt p (h x) (t x) (coins x)).isSome) ∧
    Counts s (fun x => sampleIndex p (h x) (t x) (coins x)) := by
  have hb : Counts s (fun x => sampleBits p (h x)) := hQ.clog
  have h2b : Counts s (fun x => 2 ^ sampleBits p (h x)) :=
    hb.binaryPower ((Counts.constant s 2).mul hQ) fun x => by
      obtain ⟨_, hh⟩ := sampleBits_half (pow_pos (Fact.out (p := p.Prime)).pos (h x))
      unfold sampleBits; omega
  have hrow := Writes.subrow (hb.row t) (hc.row t) Sigma.snd (Counts.column s t)
  have hval := binaryValue_counts (hb.row t) (h2b.row t) (fun z : Rows t => readTable (coins z.1) z.2) hrow
  let P (x : A) (i : Fin (t x)) := decide (binaryValue (readTable (coins x) i) < p ^ h x)
  have hP : Tests (rowInput s t) (fun z => P z.1 z.2) := hval.lt (hQ.row t)
  have hft := firstTrueIdx_counts ht P hP
  refine ⟨(hft.lt ht).same fun x => ?_, ?_⟩
  · have hfit : p ^ h x ≤ 2 ^ sampleBits p (h x) := Nat.le_pow_clog (by decide) _
    rw [sampleAttempt, dite_eq_left hfit]
    change decide (firstTrueIdx (t x) (P x) < t x) =
      (first (fun i => binaryBlock (Nat.add_sub_of_le hfit) (readTable (coins x) i))).isSome
    rw [← Option.isSome_map (f := Fin.val), first_block_eq hfit]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    cases hf : (List.finRange (t x)).find? (P x) <;> simp [firstTrueIdx, hf]
  · refine counts_decide_eq (hft.lt ht) ?_ ?_
    · have hft' : Counts (fun b : {a // firstTrueIdx (t a) (P a) < t a} => s b.1)
          (fun b => firstTrueIdx (t b.1) (P b.1)) := hft.reindex Subtype.val
      refine (hval.pull (fun b : {a // firstTrueIdx (t a) (P a) < t a} =>
          ⟨b.1, ⟨firstTrueIdx (t b.1) (P b.1), b.2⟩⟩)
        (hft'.unary.append ((Writes.input s).reindex Subtype.val))).same fun b => ?_
      have hfit : p ^ h b.1 ≤ 2 ^ sampleBits p (h b.1) := Nat.le_pow_clog (by decide) _
      have hf := (firstTrueIdx_spec (P b.1)).2.1 b.2 |>.1
      dsimp only [P] at hf
      simp only [sampleIndex, sampleAttempt, dite_eq_left hfit]
      change binaryValue (readTable (coins b.1) _) =
        ((first (fun i => binaryBlock (Nat.add_sub_of_le hfit) (readTable (coins b.1) i))).map Fin.val).getD 0
      rw [first_block_eq hfit, hf]; rfl
    · exact (Counts.constant _ 0).same fun b => by
        have hfit : p ^ h b.1 ≤ 2 ^ sampleBits p (h b.1) := Nat.le_pow_clog (by decide) _
        have hf := (firstTrueIdx_spec (P b.1)).2.2 b.2
        dsimp only [P] at hf
        simp only [sampleIndex, sampleAttempt, dite_eq_left hfit]
        change 0 = ((first (fun i => binaryBlock (Nat.add_sub_of_le hfit) (readTable (coins b.1) i))).map Fin.val).getD 0
        rw [first_block_eq hfit, hf]; rfl

theorem sampleVec_writer (hh : Counts s h) (hQ : Counts s (fun x => p ^ h x))
    {r t : A → Nat} (hr : Counts s r) (ht : Counts s t)
    (coins : ∀ x, Transcript (r x * (t x * sampleBits p (h x))))
    (hc : Writes s (fun x => List.ofFn (coins x))) :
    Tests s (fun x => sampleVecOk p (h x) (r x) (t x) (coins x)) ∧
    Writes (rowInput s r) (fun z => encodeCoeffs p (sampleVec p (h z.1) (r z.1) (t z.1) (coins z.1) z.2)) := by
  have hsub := Writes.subrow ((ht.mul hQ.clog).row r) (hc.row r) Sigma.snd (Counts.column s r)
  have ⟨hok, hidx⟩ := sampleIndex_counts p (hQ.row r) (ht.row r)
    (fun z : Rows r => readTable (coins z.1) z.2) hsub
  exact ⟨Tests.allBits hr _ hok, indexToCoeffs_writer p (hh.row r) (hQ.row r) hidx⟩

end Ops

end NPOracle.FixedModField
