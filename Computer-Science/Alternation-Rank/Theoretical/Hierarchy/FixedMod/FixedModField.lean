import Theoretical.Hierarchy.FixedMod.FixedModFieldModel
import Theoretical.Hierarchy.FixedMod.FixedModUniform
import Theoretical.Hierarchy.Field.LocalArithmetization
import Theoretical.Hierarchy.Field.CoordinateSumCheck
import Paper.FairSampling
import Theoretical.Witness.RandomCutSampling
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Defs

open scoped BigOperators Polynomial

namespace NPOracle.FixedModField

open Polynomial (C X eval coeff_add coeff_sub coeff_mul coeff_X_mul coeff_X_pow coeff_X_pow_mul'
  coeff_C coeff_C_mul coeff_one coeff_zero coeff_natDegree coeff_eq_zero_of_natDegree_lt
  degree_lt_iff_coeff_zero degree_X_pow degree_eq_natDegree degree_modByMonic_lt monic_X_pow
  natDegree_add_eq_left_of_degree_lt natDegree_X_pow natDegree_one natDegree_lt_iff_degree_lt
  natDegree_mul_le eq_zero_of_dvd_of_degree_lt modByMonic_eq_sub_mul_div
  modByMonic_eq_of_dvd_sub modByMonic_eq_self_iff eval_finsetSum eval_mul eval_C eval_prod
  eval_sub eval_X)
open LocalArithmetization RandomCutSampling FairSampling AdaptiveSATBlocks
open FixedModUniform (eventCount_congr_equiv)

/-! ### Base-`p` bijection `Fin (p ^ h) ≃ Coeffs p h` -/

private theorem sum_mul_pow_succ {p h : Nat} (f : Fin h → Nat) :
    (∑ x : Fin h, f x * (p * p ^ x.val)) = p * ∑ x : Fin h, f x * p ^ x.val := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem coeffsToIndex_lt {p : Nat} [Fact p.Prime] :
    ∀ {h : Nat} (v : Coeffs p h), coeffsToIndex p v < p ^ h
  | 0, _ => by simp [coeffsToIndex]
  | h + 1, v => by
    have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
    have hp : 0 < p := (Fact.out (p := p.Prime)).pos
    rw [coeffsToIndex, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    rw [sum_mul_pow_succ (fun x : Fin h => (v x.succ).val)]
    have h0 : (v 0).val < p := ZMod.val_lt (v 0)
    have ht : coeffsToIndex p (fun i : Fin h => v i.succ) < p ^ h :=
      coeffsToIndex_lt (fun i => v i.succ)
    unfold coeffsToIndex at ht
    have hmul : p * (∑ x : Fin h, (v x.succ).val * p ^ x.val + 1) ≤ p * p ^ h :=
      Nat.mul_le_mul_left p ht
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem indexToCoeffs_toIndex {p : Nat} [Fact p.Prime] :
    ∀ {h : Nat} (v : Coeffs p h) (i : Fin h),
      indexToCoeffs p h (coeffsToIndex p v) i = v i
  | 0, _, i => i.elim0
  | h + 1, v, i => by
    have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
    have hp : 0 < p := (Fact.out (p := p.Prime)).pos
    have hsum : coeffsToIndex p v = (v 0).val + p * coeffsToIndex p (fun j : Fin h => v j.succ) := by
      rw [coeffsToIndex, coeffsToIndex, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [sum_mul_pow_succ (fun x : Fin h => (v x.succ).val)]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [indexToCoeffs, Fin.val_zero, pow_zero, Nat.div_one, hsum, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ZMod.val_lt (v 0)), ZMod.natCast_zmod_val]
    · simp only [indexToCoeffs, Fin.val_succ, pow_succ', hsum, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt (v 0)), Nat.zero_add]
      exact indexToCoeffs_toIndex (fun j : Fin h => v j.succ) j

theorem toIndex_indexToCoeffs {p : Nat} [Fact p.Prime] :
    ∀ {h : Nat} (k : Nat), k < p ^ h → coeffsToIndex p (indexToCoeffs p h k) = k
  | 0, k, hk => by simp at hk; simp [coeffsToIndex, hk]
  | h + 1, k, hk => by
    have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
    have hp : 0 < p := (Fact.out (p := p.Prime)).pos
    rw [coeffsToIndex, Fin.sum_univ_succ]
    simp only [indexToCoeffs, Fin.val_zero, pow_zero, Nat.div_one, mul_one,
      ZMod.val_natCast, Nat.mod_mod, Fin.val_succ, pow_succ']
    rw [sum_mul_pow_succ (fun x : Fin h => (k / (p * p ^ x.val)) % p)]
    have htail : (∑ x : Fin h, (k / (p * p ^ x.val)) % p * p ^ x.val) = k / p := by
      have ih := toIndex_indexToCoeffs (h := h) (k / p) (by
        rw [Nat.div_lt_iff_lt_mul hp, mul_comm]; simpa [pow_succ'] using hk)
      simpa only [coeffsToIndex, indexToCoeffs, ZMod.val_natCast, Nat.mod_mod,
        Nat.div_div_eq_div_mul] using ih
    rw [htail, Nat.add_comm]
    exact Nat.div_add_mod k p

def indexEquiv (p h : Nat) [Fact p.Prime] : Fin (p ^ h) ≃ Coeffs p h where
  toFun k := indexToCoeffs p h k.val
  invFun v := ⟨coeffsToIndex p v, coeffsToIndex_lt v⟩
  left_inv k := Fin.ext (toIndex_indexToCoeffs k.val k.isLt)
  right_inv v := funext (indexToCoeffs_toIndex v)

theorem decodeDigit_encodeDigit {p : Nat} [Fact p.Prime] (z : ZMod p) :
    decodeDigit p (binaryTranscript (dBits p) z.val) = z := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have hle : p ≤ 2 ^ dBits p := Nat.le_pow_clog (by decide) p
  simp [decodeDigit, binaryValue_encode, Nat.mod_eq_of_lt ((ZMod.val_lt z).trans_le hle)]

theorem decodeCoeffs_surjective (p h : Nat) [Fact p.Prime] :
    Function.Surjective (decodeCoeffs p h) := by
  intro v
  refine ⟨fun k => binaryTranscript (dBits p) (v (finProdFinEquiv.symm k).1).val
    (finProdFinEquiv.symm k).2, funext fun i => ?_⟩
  rw [decodeCoeffs, show readTable (fun k => binaryTranscript (dBits p)
      (v (finProdFinEquiv.symm k).1).val (finProdFinEquiv.symm k).2) i =
      binaryTranscript (dBits p) (v i).val from funext fun j => by simp [readTable]]
  exact decodeDigit_encodeDigit (v i)

theorem equalCoeffs_iff {p h : Nat} (a b : Coeffs p h) :
    equalCoeffs a b = true ↔ a = b := by
  simp [equalCoeffs, List.all_eq_true, funext_iff]

/-! ### Polynomials and monic irreducible search over `ZMod p` -/

theorem polyOfVec_coeff (p : Nat) : ∀ (h : Nat) (v : Coeffs p h) (k : Nat),
    (polyOfVec p h v).coeff k = if hk : k < h then v ⟨k, hk⟩ else 0
  | 0, _, _ => by simp [polyOfVec]
  | h + 1, v, 0 => by simp [polyOfVec]
  | h + 1, v, k + 1 => by simp [polyOfVec, coeff_add, coeff_X_mul, polyOfVec_coeff p h]

theorem polyOfVec_degree (p h : Nat) (v : Coeffs p h) : (polyOfVec p h v).degree < h := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  simp [polyOfVec_coeff, Nat.not_lt.mpr hk]

theorem monicCand_monic (p h : Nat) [Fact p.Prime] (v : Coeffs p h) : (monicCand p h v).Monic :=
  (monic_X_pow h).add_of_left (by rw [degree_X_pow]; exact polyOfVec_degree p h v)

theorem monicCand_natDegree (p h : Nat) [Fact p.Prime] (v : Coeffs p h) :
    (monicCand p h v).natDegree = h := by
  have hd : (polyOfVec p h v).degree < (X ^ h : (ZMod p)[X]).degree := by
    rw [degree_X_pow]; exact polyOfVec_degree p h v
  rw [monicCand, natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

theorem encodedCoeff_eq {p h : Nat} (v : Coeffs p h) (k : Nat) :
    encodedCoeff v k = (monicCand p h v).coeff k := by
  rw [monicCand, coeff_add, coeff_X_pow, polyOfVec_coeff]
  by_cases hk : k < h
  · simp [encodedCoeff, hk, hk.ne]
  by_cases he : k = h
  · simp [encodedCoeff, he]
  · simp [encodedCoeff, hk, he]

private theorem cand_of_monic {p : Nat} {f : (ZMod p)[X]} (hf : f.Monic) :
    monicCand p f.natDegree (fun i => f.coeff i.val) = f := by
  ext k
  rw [← encodedCoeff_eq]
  by_cases hk : k < f.natDegree
  · simp [encodedCoeff, hk]
  by_cases he : k = f.natDegree
  · subst k; simp [encodedCoeff, coeff_natDegree, hf.leadingCoeff]
  · simp [encodedCoeff, hk, he, coeff_eq_zero_of_natDegree_lt (show f.natDegree < k by omega)]

theorem monic_irreducible_exists (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) :
    ∃ f : (ZMod p)[X], f.Monic ∧ f.natDegree = h ∧ Irreducible f := by
  let K := GaloisField p h
  obtain ⟨x, hx⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) K
  have hi : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
  have hd := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) x).mp hx
  exact ⟨minpoly (ZMod p) x, minpoly.monic hi, hd.trans (GaloisField.finrank p hh.ne'),
    minpoly.irreducible hi⟩

private theorem convCoeff_eq {p n m : Nat} (a : Coeffs p n) (b : Coeffs p m) (k : Nat) :
    convCoeff a b k = (monicCand p n a * monicCand p m b).coeff k := by
  rw [convCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (monicCand p n a).coeff i * (monicCand p m b).coeff j) k, Finset.sum_range]
  simp only [encodedCoeff_eq]

private theorem passesFactor_iff (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (v : Coeffs p h) :
    passesFactor p v = true ↔ Irreducible (monicCand p h v) := by
  have hm := monicCand_monic p h v
  have hd := monicCand_natDegree p h v
  have h1 : monicCand p h v ≠ 1 := by intro he; rw [he, natDegree_one] at hd; omega
  rw [passesFactor, decide_eq_true_eq, hm.irreducible_iff_natDegree, and_iff_right h1]
  have hmatch (i : Fin (h - 1)) (a : Coeffs p (i.val + 1)) (b : Coeffs p (h - (i.val + 1))) :
      matchesProd v a b = true ↔
        monicCand p (i.val + 1) a * monicCand p (h - (i.val + 1)) b = monicCand p h v := by
    rw [matchesProd, decide_eq_true_eq]
    constructor
    · intro heq; ext k
      by_cases hk : k < h + 1
      · simpa only [convCoeff_eq, encodedCoeff_eq] using heq ⟨k, hk⟩
      · have hmd : (monicCand p (i.val + 1) a * monicCand p (h - (i.val + 1)) b).natDegree = h := by
          rw [(monicCand_monic _ _ _).natDegree_mul (monicCand_monic _ _ _),
            monicCand_natDegree, monicCand_natDegree]; omega
        rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    · intro heq k; rw [convCoeff_eq, encodedCoeff_eq, heq]
  constructor
  · intro htest f g hmf hmg hfg
    by_contra! hpos
    have hdeg : f.natDegree + g.natDegree = h := by rwa [← hmf.natDegree_mul hmg, hfg]
    let i : Fin (h - 1) := ⟨f.natDegree - 1, by omega⟩
    let fa : Coeffs p (i.val + 1) := fun j => f.coeff j.val
    let gb : Coeffs p (h - (i.val + 1)) := fun j => g.coeff j.val
    have hfi : i.val + 1 = f.natDegree := by dsimp [i]; omega
    have hgi : h - (i.val + 1) = g.natDegree := by dsimp [i]; omega
    have hfa : monicCand p (i.val + 1) fa = f := by
      ext k; rw [← encodedCoeff_eq]
      by_cases hk : k < i.val + 1
      · simp [encodedCoeff, hk, fa]
      by_cases he : k = i.val + 1
      · subst he
        simp only [encodedCoeff, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hfi, coeff_natDegree,
          hmf.leadingCoeff]
      · simp only [encodedCoeff, hk, he, ↓reduceDIte, ↓reduceIte]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hgb : monicCand p (h - (i.val + 1)) gb = g := by
      ext k; rw [← encodedCoeff_eq]
      by_cases hk : k < h - (i.val + 1)
      · simp [encodedCoeff, hk, gb]
      by_cases he : k = h - (i.val + 1)
      · subst he
        simp only [encodedCoeff, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, hgi, coeff_natDegree,
          hmg.leadingCoeff]
      · simp only [encodedCoeff, hk, he, ↓reduceDIte, ↓reduceIte]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    obtain ⟨ka, hka⟩ := (indexEquiv p (i.val + 1)).surjective fa
    obtain ⟨kb, hkb⟩ := (indexEquiv p (h - (i.val + 1))).surjective gb
    have hbad := htest i ka kb
    simp only [Bool.not_eq_true'] at hbad
    have hm' : matchesProd v (indexToCoeffs p (i.val + 1) ka.val)
        (indexToCoeffs p (h - (i.val + 1)) kb.val) = true :=
      (hmatch i _ _).mpr (by rw [show indexToCoeffs p _ ka.val = fa from hka,
        show indexToCoeffs p _ kb.val = gb from hkb, hfa, hgb, hfg])
    rw [hm'] at hbad; cases hbad
  · intro hirr i ka kb
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hm'
    have hprod := (hmatch i _ _).mp hm'
    rcases hirr _ _ (monicCand_monic _ _ _) (monicCand_monic _ _ _) hprod with hf | hg
    · rw [monicCand_natDegree] at hf; omega
    · rw [monicCand_natDegree] at hg; omega

theorem findModulus_spec (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) :
    (findModulusIdx p h).isSome ∧ (monicCand p h (findModulus p h)).Monic ∧
      (monicCand p h (findModulus p h)).natDegree = h ∧
      Irreducible (monicCand p h (findModulus p h)) := by
  obtain ⟨f, hmf, hdf, hirr⟩ := monic_irreducible_exists p hh
  let v : Coeffs p h := fun i => f.coeff i.val
  have hv : monicCand p h v = f := by subst hdf; exact cand_of_monic hmf
  obtain ⟨k0, hk0⟩ := (indexEquiv p h).surjective v
  have hsome : (findModulusIdx p h).isSome :=
    List.find?_isSome.mpr ⟨k0, List.mem_finRange k0,
      (passesFactor_iff p hh _).mpr (by rwa [show indexToCoeffs p h k0.val = v from hk0, hv])⟩
  cases hfind : findModulusIdx p h with
  | none => simp [hfind] at hsome
  | some k =>
    have hpass : passesFactor p (indexToCoeffs p h k.val) = true := by
      unfold findModulusIdx at hfind
      exact List.find?_some (p := fun j : Fin (p ^ h) => passesFactor p (indexToCoeffs p h j.val)) hfind
    simp only [findModulus, hfind, Option.map_some, Option.getD_some, Option.isSome_some, true_and]
    exact ⟨monicCand_monic p h _, monicCand_natDegree p h _, (passesFactor_iff p hh _).mp hpass⟩

theorem fieldWidth_pos (p target : Nat) : 0 < fieldWidth p target := by
  unfold fieldWidth; omega

theorem fieldWidth_spec {p : Nat} (hp : p.Prime) (target : Nat) :
    target + 1 ≤ p ^ fieldWidth p target ∧ p ^ fieldWidth p target ≤ p * (target + 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hle : target + 1 ≤ p ^ Nat.clog p (target + 1) := Nat.le_pow_clog hp1 _
  unfold fieldWidth
  by_cases h0 : Nat.clog p (target + 1) = 0
  · rw [h0, max_eq_left (by omega), pow_one]
    rw [h0, pow_zero] at hle
    exact ⟨by omega, by nlinarith⟩
  · have hge : 1 ≤ Nat.clog p (target + 1) := by omega
    rw [max_eq_right hge]
    refine ⟨hle, ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hlt : k < Nat.clog p (target + 1) := by omega
    have hpk : p ^ k < target + 1 := (Nat.lt_clog_iff_pow_lt hp1).mp hlt
    rw [hk, pow_succ']
    exact Nat.mul_le_mul_left p hpk.le

theorem selectNodes_injective (p : Nat) [Fact p.Prime] {h d : Nat} (hd : d + 1 < p ^ h) :
    Function.Injective (selectNodes p h d) := by
  intro i j hij
  have hi : i.val + 1 < p ^ h := by omega
  have hj : j.val + 1 < p ^ h := by omega
  have h := congrArg Fin.val (@Equiv.injective _ _ (indexEquiv p h) ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ hij)
  exact Fin.ext (by simpa using h)

theorem selectNodes_nonzero (p : Nat) [Fact p.Prime] {h d : Nat} (hd : d + 1 < p ^ h)
    (i : Fin (d + 1)) : selectNodes p h d i ≠ zeroCoeffs p h := by
  intro heq
  have hi : i.val + 1 < p ^ h := by omega
  have h0 : 0 < p ^ h := by omega
  have hz : indexToCoeffs p h 0 = zeroCoeffs p h := by funext j; simp [indexToCoeffs, zeroCoeffs]
  have h := congrArg Fin.val (@Equiv.injective _ _ (indexEquiv p h) ⟨i.val + 1, hi⟩ ⟨0, h0⟩
    (heq.trans hz.symm))
  simp at h

/-! ### Arithmetic homomorphism `quotVal` and `CharP` -/

theorem quotVal_bijective (p : Nat) [Fact p.Prime] {h : Nat} (m : Coeffs p h) :
    Function.Bijective (quotVal p m) := by
  constructor
  · intro a b he
    have hp : polyOfVec p h a = polyOfVec p h b := by
      apply sub_eq_zero.mp
      apply eq_zero_of_dvd_of_degree_lt ((AdjoinRoot.mk_eq_mk).mp he)
      rw [degree_eq_natDegree (monicCand_monic p h m).ne_zero, monicCand_natDegree,
        degree_lt_iff_coeff_zero]
      intro i hi; simp [coeff_sub, polyOfVec_coeff, Nat.not_lt.mpr hi]
    funext i
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff i.val) hp
    simpa [polyOfVec_coeff, i.isLt] using hc
  · intro z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    let rem := f %ₘ monicCand p h m
    let cs : Coeffs p h := fun i => rem.coeff i.val
    have hrem : rem.degree < h := by
      simpa [rem, degree_eq_natDegree (monicCand_monic p h m).ne_zero, monicCand_natDegree] using
        degree_modByMonic_lt f (monicCand_monic p h m)
    have hf : polyOfVec p h cs = rem := by
      ext i; rw [polyOfVec_coeff]
      by_cases hi : i < h
      · simp [hi, cs]
      · rw [dite_eq_right hi, (degree_lt_iff_coeff_zero _ _).mp hrem i (Nat.not_lt.mp hi)]
    refine ⟨cs, ?_⟩
    rw [quotVal, hf, AdjoinRoot.mk_eq_mk]
    refine ⟨-(f /ₘ monicCand p h m), ?_⟩
    change f %ₘ monicCand p h m - f = _
    rw [modByMonic_eq_sub_mul_div]; ring

theorem residue_charP (p : Nat) [Fact p.Prime] {h : Nat} {m : Coeffs p h}
    [Fact (Irreducible (monicCand p h m))] : CharP (Residue p m) p :=
  RingHom.charP_iff_charP (AdjoinRoot.of (monicCand p h m)) p |>.mp (ZMod.charP p)

theorem quotVal_zero (p : Nat) {h : Nat} (m : Coeffs p h) :
    quotVal p m (zeroCoeffs p h) = 0 := by
  have hz : polyOfVec p h (zeroCoeffs p h) = 0 := by
    ext i; rw [polyOfVec_coeff, coeff_zero]; split <;> rfl
  rw [quotVal, hz, map_zero]

theorem quotVal_scalar (p : Nat) {h : Nat} (hh : 0 < h) (m : Coeffs p h) (c : Nat) :
    quotVal p m (scalarCoeffs p h c) = (c : Residue p m) := by
  have hs : polyOfVec p h (scalarCoeffs p h c) = Polynomial.C (c : ZMod p) := by
    ext i; rw [polyOfVec_coeff, coeff_C]
    by_cases hi : i < h
    · simp [hi, scalarCoeffs]
    · simp [hi, show i ≠ 0 by omega]
  rw [quotVal, hs, AdjoinRoot.mk_C, map_natCast]

theorem quotVal_one (p : Nat) {h : Nat} (hh : 0 < h) (m : Coeffs p h) :
    quotVal p m (oneCoeffs p h) = 1 := by
  simpa [oneCoeffs] using quotVal_scalar p hh m 1

theorem quotVal_bit (p : Nat) {h : Nat} (hh : 0 < h) (m : Coeffs p h) (b : Bool) :
    quotVal p m (bitCoeffs p h b) = bit (R := Residue p m) b := by
  cases b <;> simp [bitCoeffs, bit, quotVal_zero, quotVal_one p hh]

theorem quotVal_add (p : Nat) {h : Nat} (m a b : Coeffs p h) :
    quotVal p m (add a b) = quotVal p m a + quotVal p m b := by
  have he : polyOfVec p h (add a b) = polyOfVec p h a + polyOfVec p h b := by
    ext i; rw [coeff_add, polyOfVec_coeff, polyOfVec_coeff, polyOfVec_coeff]
    by_cases hi : i < h <;> simp [hi, add]
  rw [quotVal, he, map_add, quotVal, quotVal]

theorem quotVal_sub (p : Nat) {h : Nat} (m a b : Coeffs p h) :
    quotVal p m (sub a b) = quotVal p m a - quotVal p m b := by
  have he : polyOfVec p h (sub a b) = polyOfVec p h a - polyOfVec p h b := by
    ext i; rw [coeff_sub, polyOfVec_coeff, polyOfVec_coeff, polyOfVec_coeff]
    by_cases hi : i < h <;> simp [hi, sub]
  rw [quotVal, he, map_sub, quotVal, quotVal]

private noncomputable def cancelPoly {p h : Nat} (m : Coeffs p h) (shift : Nat) (f : (ZMod p)[X]) :
    (ZMod p)[X] :=
  f - Polynomial.C (f.coeff (h + shift)) * (Polynomial.X ^ shift * monicCand p h m)

private noncomputable def reducePoly {p h : Nat} (m : Coeffs p h) : Nat → (ZMod p)[X] → (ZMod p)[X]
  | 0, f => f
  | shift + 1, f => reducePoly m shift (cancelPoly m shift f)

theorem quotVal_mul (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m a b : Coeffs p h) :
    quotVal p m (mul m a b) = quotVal p m a * quotVal p m b := by
  have hcc (shift : Nat) (f : (ZMod p)[X]) (i : Nat) :
      cancelCoeff m shift f.coeff i = (cancelPoly m shift f).coeff i := by
    simp only [cancelCoeff, cancelPoly, coeff_sub, coeff_C_mul, coeff_X_pow_mul', encodedCoeff_eq]
  have hrc : ∀ steps (f : (ZMod p)[X]) i,
      reduceCoeffs m steps f.coeff i = (reducePoly m steps f).coeff i := by
    intro steps
    induction steps with
    | zero => intro _ _; rfl
    | succ s ih => intro f i; rw [reduceCoeffs, reducePoly, funext (hcc s f), ih]
  have hcz : ∀ steps (f : (ZMod p)[X]), (∀ i, h + steps ≤ i → f.coeff i = 0) →
      ∀ i, h ≤ i → (reducePoly m steps f).coeff i = 0 := by
    intro steps
    induction steps with
    | zero => intro f hb i hi; exact hb i (by omega)
    | succ s ih =>
      intro f hb i hi
      refine ih (cancelPoly m s f) (fun j hj => ?_) i hi
      rw [← hcc]; dsimp only [cancelCoeff]; simp only [show s ≤ j by omega, ↓reduceIte]
      by_cases he : j = h + s
      · simp [he, encodedCoeff]
      · rw [hb j (by omega)]; simp [encodedCoeff, show ¬(j - s < h) by omega, show j - s ≠ h by omega]
  have hcr : ∀ steps (f : (ZMod p)[X]),
      reducePoly m steps f %ₘ monicCand p h m = f %ₘ monicCand p h m := by
    intro steps
    induction steps with
    | zero => intro _; rfl
    | succ s ih =>
      intro f
      rw [reducePoly, ih]
      apply modByMonic_eq_of_dvd_sub (monicCand_monic p h m)
      refine ⟨-(Polynomial.C (f.coeff (h + s)) * Polynomial.X ^ s), ?_⟩
      simp [cancelPoly]; ring
  let f := polyOfVec p h a * polyOfVec p h b
  have hpc : prodCoeff a b = f.coeff := funext fun k => by
    rw [prodCoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (polyOfVec p h a).coeff i * (polyOfVec p h b).coeff j) k, Finset.sum_range]
    simp only [lowerCoeff, polyOfVec_coeff]
  have hlt (v : Coeffs p h) : (polyOfVec p h v).natDegree < h := by
    by_cases hz : polyOfVec p h v = 0
    · simp [hz, hh]
    · exact (natDegree_lt_iff_degree_lt hz).mpr (polyOfVec_degree p h v)
  have hfb (i : Nat) (hi : h + h ≤ i) : f.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by have := hlt a; have := hlt b; omega))
  have hz := hcz h f hfb
  have hdeg : (reducePoly m h f).degree < (monicCand p h m).degree := by
    rw [degree_eq_natDegree (monicCand_monic p h m).ne_zero, monicCand_natDegree,
      degree_lt_iff_coeff_zero]
    exact hz
  have hrem : polyOfVec p h (mul m a b) = f %ₘ monicCand p h m := by
    rw [← hcr h f, (modByMonic_eq_self_iff (monicCand_monic p h m)).mpr hdeg]
    ext i; rw [polyOfVec_coeff]
    by_cases hi : i < h
    · simpa only [dite_eq_left hi, mul, hpc] using hrc h f i
    · rw [dite_eq_right hi, hz i (Nat.not_lt.mp hi)]
  rw [quotVal, quotVal, quotVal, ← map_mul, hrem, AdjoinRoot.mk_eq_mk]
  refine ⟨-(f /ₘ monicCand p h m), ?_⟩
  rw [modByMonic_eq_sub_mul_div]; ring

theorem quotVal_inv (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m a : Coeffs p h)
    [Fact (Irreducible (monicCand p h m))] :
    quotVal p m (inv p m a) = (quotVal p m a)⁻¹ := by
  have hcorr (k : Fin (p ^ h)) (hk : findInvIdx p m a = some k) :
      quotVal p m a * quotVal p m (indexToCoeffs p h k.val) = 1 := by
    have ht : mul m a (indexToCoeffs p h k.val) = oneCoeffs p h := by
      unfold findInvIdx at hk
      exact (equalCoeffs_iff _ _).mp
        (List.find?_some (p := fun j : Fin (p ^ h) => mulEqOne m a (indexToCoeffs p h j.val)) hk)
    rw [← quotVal_mul p hh, ht, quotVal_one p hh]
  by_cases hz : quotVal p m a = 0
  · cases hf : findInvIdx p m a with
    | none => simp [inv, hf, quotVal_zero, hz]
    | some k => have := hcorr k hf; rw [hz, zero_mul] at this; exact (zero_ne_one this).elim
  · obtain ⟨b, hb⟩ := (quotVal_bijective p m).surjective (quotVal p m a)⁻¹
    obtain ⟨k0, hk0⟩ := (indexEquiv p h).surjective b
    have hsome : (findInvIdx p m a).isSome := List.find?_isSome.mpr ⟨k0, List.mem_finRange k0,
      (equalCoeffs_iff _ _).mpr ((quotVal_bijective p m).injective (by
        rw [quotVal_mul p hh, quotVal_one p hh, show indexToCoeffs p h k0.val = b from hk0, hb,
          mul_inv_cancel₀ hz]))⟩
    cases hf : findInvIdx p m a with
    | none => simp [hf] at hsome
    | some k =>
      simp only [inv, hf]
      calc quotVal p m (indexToCoeffs p h k.val)
          = (quotVal p m a)⁻¹ * (quotVal p m a * quotVal p m (indexToCoeffs p h k.val)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
        _ = (quotVal p m a)⁻¹ := by rw [hcorr k hf, mul_one]

theorem quotVal_sumCodes (p : Nat) {h : Nat} (m : Coeffs p h) (xs : List (Coeffs p h)) :
    quotVal p m (sumCodes p h xs) = (xs.map (quotVal p m)).sum := by
  induction xs with
  | nil => exact quotVal_zero p m
  | cons a xs ih =>
    change quotVal p m (add a (sumCodes p h xs)) = _
    rw [quotVal_add, ih, List.map_cons, List.sum_cons]

theorem quotVal_prodCodes (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m : Coeffs p h)
    (xs : List (Coeffs p h)) :
    quotVal p m (prodCodes p h m xs) = (xs.map (quotVal p m)).prod := by
  induction xs with
  | nil => exact quotVal_one p hh m
  | cons a xs ih =>
    change quotVal p m (mul m a (prodCodes p h m xs)) = _
    rw [quotVal_mul p hh, ih, List.map_cons, List.prod_cons]

theorem quotVal_interpVal (p : Nat) [Fact p.Prime] {h d : Nat} (hh : 0 < h) (m : Coeffs p h)
    [Fact (Irreducible (monicCand p h m))]
    (nodes samples : Fin (d + 1) → Coeffs p h) (pt : Coeffs p h) :
    quotVal p m (interpVal p m nodes samples pt) =
      (sampleInterpolation (fun i => quotVal p m (nodes i))
        (fun i => quotVal p m (samples i))).eval (quotVal p m pt) := by
  rw [interpVal, quotVal_sumCodes, List.map_ofFn, List.sum_ofFn, sampleInterpolation, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change quotVal p m (mul m (samples i) _) = _
  rw [quotVal_mul p hh, quotVal_prodCodes p hh, List.map_ofFn, List.prod_ofFn]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  congr 1
  have hf (j : Fin (d + 1)) :
      quotVal p m (if j = i then oneCoeffs p h
        else mul m (inv p m (sub (nodes i) (nodes j))) (sub pt (nodes j))) =
      if j = i then 1 else (quotVal p m (nodes i) - quotVal p m (nodes j))⁻¹ *
        (quotVal p m pt - quotVal p m (nodes j)) := by
    by_cases hj : j = i
    · simp [hj, quotVal_one p hh]
    · simp [hj, quotVal_mul p hh, quotVal_inv p hh, quotVal_sub]
  simp_rw [Function.comp_def, hf]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, mul_one]
  exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]

theorem quotVal_traceCode (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m : Coeffs p h)
    (cs : List Constraint) (xs : List (Coeffs p h)) :
    quotVal p m (traceCode m cs xs) = traceValue cs (xs.map (quotVal p m)) := by
  have hsb : ∀ k (f : (Fin k → Bool) → Coeffs p h),
      quotVal p m (sumBoolCodes p h k f) = ∑ v : Fin k → Bool, quotVal p m (f v) := by
    intro k
    induction k with
    | zero =>
      intro f
      have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
      rw [Fintype.sum_unique, sumBoolCodes, Unique.eq_default Fin.elim0]
    | succ k ih =>
      intro f
      rw [sumBoolCodes, quotVal_add, ih, ih, ← Equiv.sum_comp (Fin.consEquiv _),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
  rw [traceCode, quotVal_prodCodes p hh, List.map_map, traceValue]
  congr 1; apply List.map_congr_left; intro c _
  change quotVal p m (localValCode m c.valid _) = localExtension c.valid _
  rw [localValCode, hsb, localExtension]
  refine Finset.sum_congr rfl fun assign _ => ?_
  cases c.valid assign
  · simp [quotVal_zero]
  · simp only [ite_true, quotVal_prodCodes p hh, List.map_ofFn, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hget : quotVal p m (xs[c.wire i]?.getD (zeroCoeffs p h)) =
        (Option.map (quotVal p m) xs[c.wire i]?).getD 0 := by
      cases xs[c.wire i]? <;> simp [quotVal_zero]
    dsimp only [Function.comp_def]
    rw [List.getElem?_map]
    cases assign i
    · simp only [Bool.false_eq_true, ↓reduceIte, quotVal_sub, quotVal_one p hh, hget]
    · simp only [↓reduceIte, hget]

theorem partialSum_eq_sum_coeffs (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m : Coeffs p h)
    [Fact (Irreducible (monicCand p h m))] (cs : List Constraint) (hist : List (Coeffs p h))
    (rem : Nat) :
    let e := Equiv.ofBijective (quotVal p m) (quotVal_bijective p m)
    e.symm (SumCheck.partialSum (traceValue cs) (hist.map (quotVal p m)) rem) =
      fun c => ((∑ z : Transcript rem,
        (traceCode m cs (hist ++ List.ofFn fun j => bitCoeffs p h (z j)) c).val : Nat) : ZMod p) := by
  intro e
  apply e.injective
  rw [e.apply_symm_apply]
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have hsum : ∀ (hs : List (Coeffs p h)) (r : Nat),
      SumCheck.partialSum (traceValue cs) (hs.map (quotVal p m)) r =
        quotVal p m (fun c => ∑ z : Transcript r,
          traceCode m cs (hs ++ List.ofFn fun j => bitCoeffs p h (z j)) c) := by
    intro hs r
    induction r generalizing hs with
    | zero =>
      have : Unique (Transcript 0) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩
      simp [SumCheck.partialSum, quotVal_traceCode p hh]
    | succ r ih =>
      rw [SumCheck.partialSum, ← quotVal_zero p m, ← quotVal_one p hh m,
        ← List.map_singleton, ← List.map_append, ← List.map_singleton, ← List.map_append,
        ih, ih, ← quotVal_add]
      congr 1; funext c
      rw [← Equiv.sum_comp (Fin.consEquiv _), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      simp [add, List.ofFn_succ, List.append_assoc, bitCoeffs]
  rw [hsum hist rem]
  congr 1; funext c; simp

theorem quotVal_affinePoint (p : Nat) [Fact p.Prime] {h n : Nat} (hh : 0 < h) (m : Coeffs p h)
    (x : Transcript n) (t : Coeffs p h) (dir : Fin n → Coeffs p h) (i : Fin n) :
    quotVal p m (affinePoint m x t dir i) =
      bit (x i) + quotVal p m t * quotVal p m (dir i) := by
  rw [affinePoint, quotVal_add, quotVal_bit p hh, quotVal_mul p hh]

/-! ### Sum-check equivalence, completeness, soundness, and rejection sampling -/

private theorem checkEdges_cons {p h : Nat} (e : Edge p h) (es : List (Edge p h))
    (x last : Coeffs p h) :
    checkEdges (e :: es) x last = (equalCoeffs e.incoming x && checkEdges es e.outgoing last) := by
  have hflag : ∀ (xs : List (Edge p h)) (fl : Bool) (y : Coeffs p h),
      ((xs.foldl advanceEdge (fl, y)).1 && equalCoeffs (xs.foldl advanceEdge (fl, y)).2 last) =
        (fl && checkEdges xs y last) := by
    intro xs
    induction xs with
    | nil => intro fl y; simp [checkEdges]
    | cons u us ih =>
      intro fl y
      rw [List.foldl_cons, advanceEdge, ih]
      dsimp only
      conv_rhs => rw [checkEdges, List.foldl_cons, advanceEdge]
      rw [Bool.true_and, ih, Bool.and_assoc]
  rw [checkEdges, List.foldl_cons, advanceEdge, Bool.true_and, hflag]

theorem verifySumCheck_eq_passes (p : Nat) [Fact p.Prime] {h : Nat} (hh : 0 < h) (m : Coeffs p h)
    [Fact (Irreducible (monicCand p h m))] [DecidableEq (Residue p m)]
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → Coeffs p h)
    (provide : List (Coeffs p h) → Nat → Fin (degreeBound cs + 1) → Coeffs p h)
    (total : Nat) :
    let e := Equiv.ofBijective (quotVal p m) (quotVal_bijective p m)
    let prover : List (Residue p m) → (Residue p m)[X] := fun hs =>
      sampleInterpolation (fun j => quotVal p m (nodes j))
        (fun j => quotVal p m (provide (hs.map e.symm) (total - (hs.length + 1)) j))
    ∀ {r : Nat} (hist : List (Coeffs p h)) (_hlen : hist.length + r = total)
      (tape : Fin r → Coeffs p h) (claim : Coeffs p h),
      verifySumCheck p m cs nodes hist tape
        (fun i => provide (hist ++ (List.ofFn tape).take i.val) (r - (i.val + 1))) claim =
      SumCheck.passes (traceValue cs) prover (degreeBound cs) (hist.map (quotVal p m))
        (fun i => quotVal p m (tape i)) (quotVal p m claim) := by
  intro e prover r
  induction r with
  | zero =>
    intro hist _ _ claim
    apply Bool.eq_iff_iff.mpr
    simp only [verifySumCheck, checkEdges, SumCheck.passes, List.ofFn_zero, List.foldl_nil,
      Bool.true_and, equalCoeffs_iff, decide_eq_true_eq, List.append_nil]
    rw [← (quotVal_bijective p m).injective.eq_iff, quotVal_traceCode p hh]
  | succ r ih =>
    intro hist hlen tape claim
    have hr : total - (hist.length + 1) = r := by omega
    have hmap : (hist.map (quotVal p m)).map e.symm = hist := by
      rw [List.map_map]; simp [Function.comp_def, e]
    have hdeg : (prover (hist.map (quotVal p m))).natDegree ≤ degreeBound cs :=
      sample_interpolation_degree _ _
    have hev (pt : Coeffs p h) :
        (prover (hist.map (quotVal p m))).eval (quotVal p m pt) =
          quotVal p m (interpVal p m nodes (provide hist r) pt) := by
      rw [quotVal_interpVal p hh]; simp [prover, hmap, hr]
    have hhead : equalCoeffs (mkEdge p m nodes (provide hist r) (tape 0)).incoming claim =
        decide ((prover (hist.map (quotVal p m))).eval 0 +
          (prover (hist.map (quotVal p m))).eval 1 = quotVal p m claim) := by
      apply Bool.eq_iff_iff.mpr
      rw [equalCoeffs_iff, decide_eq_true_eq, ← (quotVal_bijective p m).injective.eq_iff,
        mkEdge, quotVal_add, ← quotVal_zero p m, ← quotVal_one p hh m, hev, hev]
    have htail := ih (hist ++ [tape 0]) (by simp; omega) (fun i => tape i.succ)
      (interpVal p m nodes (provide hist r) (tape 0))
    simp only [verifySumCheck, List.ofFn_succ, checkEdges_cons, SumCheck.passes, hdeg, decide_true,
      Bool.true_and, Fin.val_zero, List.take_zero, List.append_nil, Nat.add_sub_cancel] at htail ⊢
    rw [hhead, hev (tape 0)]
    congr 1
    simpa only [verifySumCheck, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
      List.append_assoc, List.singleton_append, List.map_append, List.map_singleton,
      Nat.succ_sub_succ_eq_sub, mkEdge] using htail

private theorem attempt_none_prob {d r t b : Nat} (hsize : d + r = 2 ^ b) (hhalf : 2 * r ≤ 2 ^ b) :
    (eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = none) : ℝ) /
      Fintype.card (Transcript (t * b)) ≤ (1 / 2 : ℝ) ^ t := by
  let te : Transcript (t * b) ≃ Tape d r t :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => binaryBlock hsize))
  have hbij : {c // attempt (binaryBlock hsize) t c = none} ≃ {u // first u = none} :=
    te.subtypeEquiv (fun _ => Iff.rfl)
  rw [eventCount_card, Nat.card_congr hbij, ← Nat.card_eq_fintype_card, Nat.card_congr te]
  exact failure_probability_half d r t b hsize hhalf

theorem attempt_some_uniform {d r t b : Nat} (hsize : d + r = 2 ^ b) (u v : Fin d) :
    eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = some u) =
      eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = some v) := by
  let te : Transcript (t * b) ≃ Tape d r t :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => binaryBlock hsize))
  have hbu : {c // attempt (binaryBlock hsize) t c = some u} ≃ {x // first x = some u} :=
    te.subtypeEquiv (fun _ => Iff.rfl)
  have hbv : {c // attempt (binaryBlock hsize) t c = some v} ≃ {x // first x = some v} :=
    te.subtypeEquiv (fun _ => Iff.rfl)
  rw [eventCount_card, eventCount_card, Nat.card_congr hbu, Nat.card_congr hbv]
  exact uniform_among_acceptances u v

theorem attempt_some_le {d r t b : Nat} (hsize : d + r = 2 ^ b) (u : Fin d) :
    d * eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = some u) ≤
      Fintype.card (Transcript (t * b)) := by
  classical
  have hsum : d * eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = some u) =
      ∑ v : Fin d, eventCount (Transcript (t * b)) (fun c => attempt (binaryBlock hsize) t c = some v) := by
    rw [Finset.sum_congr rfl fun v _ => (attempt_some_uniform hsize v u)]
    simp
  rw [hsum]
  let S (v : Fin d) : Finset (Transcript (t * b)) :=
    Finset.univ.filter fun c => attempt (binaryBlock hsize) t c = some v
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin d)) S := by
    intro a _ b _ hab
    change Disjoint (S a) (S b)
    rw [Finset.disjoint_left]
    intro c ha hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (Option.some.inj (ha.symm.trans hb))
  have hcard : (∑ v : Fin d, (S v).card) = (Finset.univ.biUnion S).card :=
    (Finset.card_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)).symm
  refine le_trans ?_ (Finset.card_le_univ (Finset.univ.biUnion S))
  rw [← hcard]
  exact Finset.sum_le_sum fun v _ => by unfold eventCount S; convert le_rfl

theorem sampleBits_half {d : Nat} (hd : 0 < d) :
    d ≤ 2 ^ Nat.clog 2 d ∧ 2 * (2 ^ Nat.clog 2 d - d) ≤ 2 ^ Nat.clog 2 d := by
  have hle : d ≤ 2 ^ Nat.clog 2 d := Nat.le_pow_clog (by decide) d
  refine ⟨hle, ?_⟩
  cases hb : Nat.clog 2 d with
  | zero => rw [hb, pow_zero] at hle; omega
  | succ k =>
    have hlt : 2 ^ k < d := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    rw [pow_succ]; omega

theorem sampleVec_bad_bound (p : Nat) [Fact p.Prime] (h r : Nat) (P : (Fin r → Coeffs p h) → Prop) :
    let t := sampleTries r
    let b := sampleBits p h
    (eventCount (Transcript (r * (t * b))) (fun c => P (sampleVec p h r t c)) : ℝ) /
      Fintype.card (Transcript (r * (t * b))) ≤
      (1 / 16 : ℝ) + (eventCount (Fin r → Coeffs p h) P : ℝ) / Fintype.card (Fin r → Coeffs p h) := by
  classical
  intro t b
  set Q := p ^ h
  have hQ : 0 < Q := pow_pos (Fact.out (p := p.Prime)).pos h
  obtain ⟨hfit, hhalf⟩ := sampleBits_half hQ
  have hsize : Q + (2 ^ b - Q) = 2 ^ b := Nat.add_sub_of_le hfit
  let blk := binaryBlock hsize
  let T := Transcript (t * b)
  let e : Transcript (r * (t * b)) ≃ (Fin r → T) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  have hT : 0 < Fintype.card T := Fintype.card_pos
  have hTr : (0 : ℝ) < (Fintype.card T : ℝ) ^ r := by positivity
  have hQr : (0 : ℝ) < (Q : ℝ) ^ r := by positivity
  let fail (i : Fin r) (f : Fin r → T) : Prop := attempt blk t (f i) = none
  let hit (v : Fin r → Fin Q) (f : Fin r → T) : Prop := ∀ i, attempt blk t (f i) = some (v i)
  have hcov : eventCount (Transcript (r * (t * b))) (fun c => P (sampleVec p h r t c)) ≤
      (∑ i : Fin r, eventCount (Fin r → T) (fail i)) +
      ∑ v ∈ Finset.univ.filter (fun v : Fin r → Fin Q => P (fun i => indexToCoeffs p h (v i).val)),
        eventCount (Fin r → T) (hit v) := by
    have heq := eventCount_congr_equiv e
      (P := fun c => P (sampleVec p h r t c))
      (Q := fun f => P (fun i => indexToCoeffs p h ((attempt blk t (f i)).map Fin.val |>.getD 0)))
      (fun c => by
        have (i : Fin r) : sampleIndex p h t (readTable c i) =
            ((attempt blk t (e c i)).map Fin.val).getD 0 := by
          have hfit' : p ^ h ≤ 2 ^ sampleBits p h := hfit
          dsimp only [sampleIndex, sampleAttempt, blk, e]
          rw [dite_eq_left hfit']
          rfl
        exact (congrArg P (funext fun i => congrArg (indexToCoeffs p h) (this i))).to_iff)
    rw [heq]
    let A := Finset.univ.filter fun f : Fin r → T =>
      P (fun i => indexToCoeffs p h ((attempt blk t (f i)).map Fin.val |>.getD 0))
    let B := (Finset.univ : Finset (Fin r)).biUnion (fun i => Finset.univ.filter (fail i))
    let C := (Finset.univ.filter fun v : Fin r → Fin Q => P (fun i => indexToCoeffs p h (v i).val)).biUnion
      (fun v => Finset.univ.filter (hit v))
    have hsub : A ⊆ B ∪ C := by
      intro f hf
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      by_cases hex : ∃ i, attempt blk t (f i) = none
      · obtain ⟨i, hi⟩ := hex
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [fail] using hi⟩)
      · push Not at hex
        have hsome (i : Fin r) : (attempt blk t (f i)).isSome := Option.isSome_iff_ne_none.mpr (hex i)
        let v (i : Fin r) : Fin Q := (attempt blk t (f i)).get (hsome i)
        have hv (i : Fin r) : attempt blk t (f i) = some (v i) := (Option.some_get (hsome i)).symm
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, ?_, by simpa [hit] using hv⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [hv] using hf
    calc eventCount (Fin r → T) _
        = A.card := by unfold eventCount A; convert rfl
      _ ≤ (B ∪ C).card := Finset.card_le_card hsub
      _ ≤ B.card + C.card := Finset.card_union_le B C
      _ ≤ _ := Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le |>.trans_eq (by
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by unfold eventCount; convert rfl)
  have hpi {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → T → Prop) :
      eventCount (ι → T) (fun f => ∀ i, S i (f i)) = ∏ i, eventCount T (S i) := by
    let ep : {f : ι → T // ∀ i, S i (f i)} ≃ ∀ i, {x : T // S i x} :=
      ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
       fun _ => rfl, fun _ => rfl⟩
    rw [eventCount_card, Nat.card_congr ep, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (eventCount_card T (S i)).symm
  have hfail_le (i : Fin r) :
      (eventCount (Fin r → T) (fail i) : ℝ) / (Fintype.card T : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ t := by
    let ep : {f : Fin r → T // fail i f} ≃
        {x : T // attempt blk t x = none} × ({j : Fin r // j ≠ i} → T) :=
      ⟨fun f => (⟨f.1 i, f.2⟩, fun j => f.1 j.1),
       fun q => ⟨fun j => if hj : j = i then q.1.1 else q.2 ⟨j, hj⟩, by simp [fail, q.1.2]⟩,
       fun f => Subtype.ext (funext fun j => by by_cases hj : j = i <;> simp [hj]),
       fun q => Prod.ext (Subtype.ext (by simp)) (funext fun j => by simp [j.2])⟩
    have hfi : eventCount (Fin r → T) (fail i) =
        eventCount T (fun c => attempt blk t c = none) * Fintype.card T ^ (r - 1) := by
      rw [eventCount_card, Nat.card_congr ep, Nat.card_prod, ← eventCount_card,
        Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq]
    rw [hfi, Nat.cast_mul, Nat.cast_pow]
    have hr1 : 1 ≤ r := by have := i.isLt; omega
    have hpow : (Fintype.card T : ℝ) ^ r = Fintype.card T * (Fintype.card T : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
    exact attempt_none_prob hsize hhalf
  have hhit_le (v : Fin r → Fin Q) :
      (eventCount (Fin r → T) (hit v) : ℝ) / (Fintype.card T : ℝ) ^ r ≤ 1 / (Q : ℝ) ^ r := by
    have hhv : eventCount (Fin r → T) (hit v) =
        ∏ i : Fin r, eventCount T (fun c => attempt blk t c = some (v i)) :=
      hpi (fun i c => attempt blk t c = some (v i))
    rw [hhv, div_le_div_iff₀ hTr hQr, one_mul]
    have hnat : (∏ i : Fin r, eventCount T (fun c => attempt blk t c = some (v i))) * Q ^ r ≤
        Fintype.card T ^ r := by
      calc (∏ i : Fin r, eventCount T (fun c => attempt blk t c = some (v i))) * Q ^ r
          = ∏ i : Fin r, (Q * eventCount T (fun c => attempt blk t c = some (v i))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_comm]
        _ ≤ ∏ _i : Fin r, Fintype.card T :=
            Finset.prod_le_prod fun i _ => attempt_some_le hsize (v i)
        _ = Fintype.card T ^ r := by simp
    exact_mod_cast hnat
  have hcardE : (Fintype.card (Transcript (r * (t * b))) : ℝ) = (Fintype.card T : ℝ) ^ r := by
    rw [Fintype.card_congr e]; simp
  have hcardC : Fintype.card (Fin r → Coeffs p h) = Q ^ r := by
    rw [Fintype.card_congr (Equiv.piCongrRight fun _ => (indexEquiv p h).symm)]
    simp [Q]
  have hbadEq : (Finset.univ.filter fun v : Fin r → Fin Q =>
      P (fun i => indexToCoeffs p h (v i).val)).card = eventCount (Fin r → Coeffs p h) P := by
    have := eventCount_congr_equiv (Equiv.piCongrRight fun _ : Fin r => indexEquiv p h)
      (P := fun v => P (fun i => indexToCoeffs p h (v i).val)) (Q := P) (fun _ => Iff.rfl)
    rw [← this]; unfold eventCount; convert rfl
  have hpowr : (r : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 / 16 := by
    have h2 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    have h16 : (1 / 2 : ℝ) ^ t = (1 / 2 : ℝ) ^ r * (1 / 16 : ℝ) := by
      dsimp [t, sampleTries]; rw [pow_add]; norm_num
    rw [h16, ← mul_assoc]
    have hle1 : (r : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast h2
    linarith
  rw [hcardE, hcardC, Nat.cast_pow]
  calc (eventCount (Transcript (r * (t * b))) (fun c => P (sampleVec p h r t c)) : ℝ) /
        (Fintype.card T : ℝ) ^ r
      ≤ ((∑ i : Fin r, (eventCount (Fin r → T) (fail i) : ℝ)) +
         ∑ v ∈ Finset.univ.filter (fun v : Fin r → Fin Q => P (fun i => indexToCoeffs p h (v i).val)),
          (eventCount (Fin r → T) (hit v) : ℝ)) / (Fintype.card T : ℝ) ^ r := by
        apply div_le_div_of_nonneg_right _ hTr.le
        exact_mod_cast hcov
    _ = (∑ i : Fin r, (eventCount (Fin r → T) (fail i) : ℝ) / (Fintype.card T : ℝ) ^ r) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin r → Fin Q => P (fun i => indexToCoeffs p h (v i).val)),
          (eventCount (Fin r → T) (hit v) : ℝ) / (Fintype.card T : ℝ) ^ r) := by
        simp only [div_eq_mul_inv, add_mul, Finset.sum_mul]
    _ ≤ (∑ _i : Fin r, (1 / 2 : ℝ) ^ t) +
        (∑ _v ∈ Finset.univ.filter (fun v : Fin r → Fin Q => P (fun i => indexToCoeffs p h (v i).val)),
          1 / (Q : ℝ) ^ r) :=
        add_le_add (Finset.sum_le_sum fun i _ => hfail_le i) (Finset.sum_le_sum fun v _ => hhit_le v)
    _ ≤ (1 / 16 : ℝ) + (eventCount (Fin r → Coeffs p h) P : ℝ) / (Q : ℝ) ^ r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbadEq,
          mul_one_div]
        linarith

theorem sampleVec_fail_bound (p : Nat) [Fact p.Prime] (h r : Nat) :
    let t := sampleTries r
    let b := sampleBits p h
    16 * eventCount (Transcript (r * (t * b))) (fun c => sampleVecOk p h r t c = false) ≤
      Fintype.card (Transcript (r * (t * b))) := by
  classical
  intro t b
  set Q := p ^ h
  have hQ : 0 < Q := pow_pos (Fact.out (p := p.Prime)).pos h
  obtain ⟨hfit, hhalf⟩ := sampleBits_half hQ
  have hsize : Q + (2 ^ b - Q) = 2 ^ b := Nat.add_sub_of_le hfit
  let blk := binaryBlock hsize
  let T := Transcript (t * b)
  let e : Transcript (r * (t * b)) ≃ (Fin r → T) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  have hTr : (0 : ℝ) < (Fintype.card T : ℝ) ^ r := by positivity
  let fail (i : Fin r) (f : Fin r → T) : Prop := attempt blk t (f i) = none
  have hcov : eventCount (Transcript (r * (t * b))) (fun c => sampleVecOk p h r t c = false) ≤
      ∑ i : Fin r, eventCount (Fin r → T) (fail i) := by
    have heq := eventCount_congr_equiv e
      (P := fun c => sampleVecOk p h r t c = false)
      (Q := fun f => ∃ i : Fin r, fail i f) (fun c => by
        have hfit' : p ^ h ≤ 2 ^ sampleBits p h := hfit
        simp only [sampleVecOk, List.all_eq_false, List.mem_ofFn, id_eq, exists_exists_eq_and,
          Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
          sampleAttempt, dite_eq_left hfit', fail, blk, e]
        rfl)
    rw [heq]
    let B := (Finset.univ : Finset (Fin r)).biUnion fun i => Finset.univ.filter (fail i)
    have hsub : Finset.univ.filter (fun f : Fin r → T => ∃ i : Fin r, fail i f) ⊆ B := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨i, hi⟩ := hf
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hi⟩
    calc eventCount (Fin r → T) (fun f => ∃ i : Fin r, fail i f)
        = (Finset.univ.filter fun f : Fin r → T => ∃ i : Fin r, fail i f).card := by
          unfold eventCount; convert rfl
      _ ≤ B.card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin r, (Finset.univ.filter (fail i)).card := Finset.card_biUnion_le
      _ = ∑ i : Fin r, eventCount (Fin r → T) (fail i) :=
          Finset.sum_congr rfl fun _ _ => by unfold eventCount; convert rfl
  have hfail_le (i : Fin r) :
      (eventCount (Fin r → T) (fail i) : ℝ) / (Fintype.card T : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ t := by
    let ep : {f : Fin r → T // fail i f} ≃
        {x : T // attempt blk t x = none} × ({j : Fin r // j ≠ i} → T) :=
      ⟨fun f => (⟨f.1 i, f.2⟩, fun j => f.1 j.1),
       fun q => ⟨fun j => if hj : j = i then q.1.1 else q.2 ⟨j, hj⟩, by simp [fail, q.1.2]⟩,
       fun f => Subtype.ext (funext fun j => by by_cases hj : j = i <;> simp [hj]),
       fun q => Prod.ext (Subtype.ext (by simp)) (funext fun j => by simp [j.2])⟩
    have hfi : eventCount (Fin r → T) (fail i) =
        eventCount T (fun c => attempt blk t c = none) * Fintype.card T ^ (r - 1) := by
      rw [eventCount_card, Nat.card_congr ep, Nat.card_prod, ← eventCount_card,
        Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_subtype_eq]
    rw [hfi, Nat.cast_mul, Nat.cast_pow]
    have hr1 : 1 ≤ r := by have := i.isLt; omega
    have hpow : (Fintype.card T : ℝ) ^ r = Fintype.card T * (Fintype.card T : ℝ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]
    exact attempt_none_prob hsize hhalf
  have hreal : (eventCount (Transcript (r * (t * b))) (fun c => sampleVecOk p h r t c = false) : ℝ) /
      (Fintype.card T : ℝ) ^ r ≤ 1 / 16 := by
    calc _ ≤ (∑ i : Fin r, (eventCount (Fin r → T) (fail i) : ℝ) / (Fintype.card T : ℝ) ^ r) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcov) hTr.le
      _ ≤ (r : ℝ) * (1 / 2 : ℝ) ^ t := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hfail_le i
      _ ≤ 1 / 16 := by
          have h2 : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
          have h16 : (1 / 2 : ℝ) ^ t = (1 / 2 : ℝ) ^ r * (1 / 16 : ℝ) := by
            dsimp [t, sampleTries]; rw [pow_add]; norm_num
          rw [h16, ← mul_assoc]
          have hle1 : (r : ℝ) * (1 / 2 : ℝ) ^ r ≤ 1 := by
            rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast h2
          linarith
  have hcardE : Fintype.card (Transcript (r * (t * b))) = Fintype.card T ^ r := by
    rw [Fintype.card_congr e]; simp
  rw [hcardE]
  have hmul := (div_le_iff₀ hTr).mp hreal
  exact_mod_cast (show (16 : ℝ) * eventCount _ _ ≤ (Fintype.card T : ℝ) ^ r by linarith)

theorem sampleVec_ok_uniform (p : Nat) [Fact p.Prime] (h r t : Nat) (u v : Fin r → Fin (p ^ h)) :
    eventCount (Transcript (r * (t * sampleBits p h)))
      (fun c => sampleVecOk p h r t c = true ∧ sampleVec p h r t c = fun i => indexToCoeffs p h (u i).val) =
    eventCount (Transcript (r * (t * sampleBits p h)))
      (fun c => sampleVecOk p h r t c = true ∧ sampleVec p h r t c = fun i => indexToCoeffs p h (v i).val) := by
  have hQ : 0 < p ^ h := pow_pos (Fact.out (p := p.Prime)).pos h
  have hfit : p ^ h ≤ 2 ^ sampleBits p h := Nat.le_pow_clog (by decide) (p ^ h)
  have hsize : p ^ h + (2 ^ sampleBits p h - p ^ h) = 2 ^ sampleBits p h := Nat.add_sub_of_le hfit
  let T := Transcript (t * sampleBits p h)
  let e : Transcript (r * (t * sampleBits p h)) ≃ (Fin r → T) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  have hcnt (w : Fin r → Fin (p ^ h)) :
      eventCount (Transcript (r * (t * sampleBits p h)))
        (fun c => sampleVecOk p h r t c = true ∧ sampleVec p h r t c = fun i => indexToCoeffs p h (w i).val) =
      ∏ i : Fin r, eventCount T (fun x => attempt (binaryBlock hsize) t x = some (w i)) := by
    have heq := eventCount_congr_equiv e
      (P := fun c => sampleVecOk p h r t c = true ∧ sampleVec p h r t c = fun i => indexToCoeffs p h (w i).val)
      (Q := fun f => ∀ i, attempt (binaryBlock hsize) t (f i) = some (w i)) (fun c => by
        constructor
        · rintro ⟨hok, hvec⟩ i
          have his : (sampleAttempt p h t (readTable c i)).isSome = true := by
            simp only [sampleVecOk, List.all_eq_true, List.mem_ofFn, id_eq,
              forall_exists_index, forall_apply_eq_imp_iff] at hok
            exact hok i
          have hvi : indexToCoeffs p h (((sampleAttempt p h t (readTable c i)).map Fin.val).getD 0) =
              indexToCoeffs p h (w i).val := congrFun hvec i
          unfold sampleAttempt at hvi his
          rw [dite_eq_left hfit] at hvi his
          cases ha : attempt (binaryBlock hsize) t (readTable c i) with
          | none => rw [ha] at his; cases his
          | some k =>
            rw [ha, Option.map_some, Option.getD_some] at hvi
            have hkw : k = w i := (indexEquiv p h).injective hvi
            subst hkw; exact ha
        · intro hall
          refine ⟨?_, funext fun i => ?_⟩
          · simp only [sampleVecOk, List.all_eq_true, List.mem_ofFn, id_eq,
              forall_exists_index, forall_apply_eq_imp_iff]
            intro i; unfold sampleAttempt; rw [dite_eq_left hfit]
            change (attempt (binaryBlock hsize) t (e c i)).isSome = true
            rw [hall i]; rfl
          · change indexToCoeffs p h (((sampleAttempt p h t (readTable c i)).map Fin.val).getD 0) = _
            unfold sampleAttempt; rw [dite_eq_left hfit]
            change indexToCoeffs p h (((attempt (binaryBlock hsize) t (e c i)).map Fin.val).getD 0) = _
            rw [hall i]; rfl)
    rw [heq]
    let ep : {f : Fin r → T // ∀ i, attempt (binaryBlock hsize) t (f i) = some (w i)} ≃
        ∀ i, {x : T // attempt (binaryBlock hsize) t x = some (w i)} :=
      ⟨fun f i => ⟨f.1 i, f.2 i⟩, fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
       fun _ => rfl, fun _ => rfl⟩
    rw [eventCount_card, Nat.card_congr ep, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => (eventCount_card T _).symm
  rw [hcnt u, hcnt v]
  exact Finset.prod_congr rfl fun i _ => attempt_some_uniform hsize (u i) (v i)

end NPOracle.FixedModField
