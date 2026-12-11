import Theoretical.Probability.FiniteVariation
import Theoretical.Encryption.InnerMatrixScheme
import Theoretical.Primitives.KEStatementEncodingArithmetic

/-! # Exact modulo bias of the actual finite bit sampler

All formulas count the full tape space. Uniformity of the unsigned bit codec is
proved by an explicit equivalence, rather than assumed as a sampling premise.
-/
namespace NuSeal.ModuloSampler
open scoped BigOperators
open FiniteRealLaw

/-- Number of occurrences of a residue in `[0,T)`. -/
def fiberCount (T q a : Nat) : Nat := T / q + if a < T % q then 1 else 0

theorem quotient_lt_fiberCount {T q a x : Nat} (_hq : 0 < q) (_ha : a < q)
    (hx : x < T) (hm : x % q = a) : x / q < fiberCount T q a := by
  have hd := Nat.div_le_div_right (Nat.le_of_lt hx) (c := q)
  have hx' := Nat.mod_add_div x q
  have ht' := Nat.mod_add_div T q
  unfold fiberCount
  split_ifs with har
  · omega
  · have hne : x / q ≠ T / q := by
      intro he
      rw [hm, he] at hx'
      omega
    omega

theorem mul_add_lt_of_lt_fiberCount {T q a k : Nat} (hq : 0 < q) (ha : a < q)
    (hk : k < fiberCount T q a) : a + q * k < T := by
  have ht := Nat.mod_add_div T q
  have hr := Nat.mod_lt T hq
  unfold fiberCount at hk
  by_cases hkd : k < T / q
  · have hmul := Nat.mul_le_mul_left q (show k + 1 ≤ T / q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have he : k = T / q := by split_ifs at hk <;> omega
    have har : a < T % q := by split_ifs at hk <;> omega
    rw [he]
    omega

/-- The quotient indexes a modulo fiber without rejection or duplicate ranks. -/
def fiberEquiv (T q : Nat) (hq : 0 < q) (a : Fin q) :
    {x : Fin T // x.val % q = a.val} ≃ Fin (fiberCount T q a.val) where
  toFun x := ⟨x.val.val / q,
    quotient_lt_fiberCount hq a.isLt x.val.isLt x.property⟩
  invFun k := ⟨⟨a.val + q * k.val,
    mul_add_lt_of_lt_fiberCount hq a.isLt k.isLt⟩, by simp [Nat.add_mod, Nat.mod_eq_of_lt a.isLt]⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    exact (by simpa [x.property] using Nat.mod_add_div x.val.val q)
  right_inv k := by
    apply Fin.ext
    simp [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt a.isLt]

theorem fiber_card (T q : Nat) (hq : 0 < q) (a : Fin q) :
    (Finset.univ.filter (fun x : Fin T => x.val % q = a.val)).card =
      fiberCount T q a.val := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (fiberEquiv T q hq a)).trans (Fintype.card_fin _)

def modMap (T q : Nat) [NeZero q] (x : Fin T) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩

noncomputable def moduloLaw (T q : Nat) [NeZero T] [NeZero q] : FiniteRealLaw (Fin q) :=
  (uniform (Fin T)).map (modMap T q)

theorem moduloLaw_weight (T q : Nat) [NeZero T] [NeZero q] (a : Fin q) :
    (moduloLaw T q).weight a = (fiberCount T q a.val : ℝ) / T := by
  classical
  have he : ∀ x : Fin T, modMap T q x = a ↔ x.val % q = a.val :=
    fun x => Fin.ext_iff
  simp only [moduloLaw, map, uniform, he, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Fintype.card_fin, ← div_eq_mul_inv]
  rw [fiber_card T q (Nat.pos_of_ne_zero (NeZero.ne q))]

/-- The actual sampler's sum-of-powers codec equals the verified little-endian codec. -/
theorem bitsNat_eq_wordValue {w : Nat} (bits : Fin w → Bool) :
    InnerMatrixScheme.bitsNat bits = NandArithmetic.wordValue bits := by
  induction w with
  | zero => simp [InnerMatrixScheme.bitsNat, NandArithmetic.wordValue]
  | succ w ih =>
    simp only [InnerMatrixScheme.bitsNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      Fin.val_succ, pow_succ]
    rw [NandArithmetic.wordValue, ← ih]
    unfold InnerMatrixScheme.bitsNat
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases hb : bits i.succ <;> simp [hb, Nat.mul_comm]

theorem bitsNat_eq_decodeNat {w : Nat} (bits : Fin w → Bool) :
    InnerMatrixScheme.bitsNat bits = KEStatementEncoding.decodeNat bits := by
  rw [bitsNat_eq_wordValue, KEStatementEncoding.decodeNat_eq_wordValue]

def bitsEquiv (w : Nat) : (Fin w → Bool) ≃ Fin (2 ^ w) where
  toFun bits := ⟨InnerMatrixScheme.bitsNat bits, by
    rw [bitsNat_eq_decodeNat]
    exact KEStatementEncoding.decodeNat_lt bits⟩
  invFun a := KEStatementEncoding.encodeNat w a.val
  left_inv bits := by
    dsimp
    rw [bitsNat_eq_decodeNat, KEStatementEncoding.encodeNat_decodeNat]
  right_inv a := by
    apply Fin.ext
    simp only [bitsNat_eq_decodeNat, KEStatementEncoding.decodeNat_encodeNat,
      Nat.mod_eq_of_lt a.isLt]

theorem uniform_bits_value (w : Nat) :
    (uniform (Fin w → Bool)).map (bitsEquiv w) = uniform (Fin (2 ^ w)) :=
  uniform_map_equiv (bitsEquiv w)

theorem uniform_bits_modulo (w q : Nat) [NeZero q] :
    (uniform (Fin w → Bool)).map (fun bits => modMap (2 ^ w) q (bitsEquiv w bits)) =
      moduloLaw (2 ^ w) q := by
  change (uniform (Fin w → Bool)).map (modMap (2 ^ w) q ∘ bitsEquiv w) = _
  rw [← map_map, uniform_bits_value]
  rfl

end NuSeal.ModuloSampler
