import Theoretical.Probability.ModuloSamplerBias

/-! # The actual residue and fixed-weight samplers satisfy the original bias bounds

No ideal distribution is substituted for the executable sampler. The ideal
laws occur only on the other side of an explicit total-variation comparison.
-/
namespace NuSeal.ModuloSampler
open scoped BigOperators
open FiniteRealLaw InnerMatrixScheme

def residueEquiv (q : Nat) [NeZero q] : Fin q ≃ ZMod q where
  toFun a := (a.val : ZMod q)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv a := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt])
  right_inv := ZMod.natCast_zmod_val

noncomputable def actualResidueLaw (c : Config) : FiniteRealLaw (ZMod c.q) :=
  (uniform (Fin c.residueWidth → Bool)).map (residue c)

theorem residue_eq_modulo (c : Config) (bits : Fin c.residueWidth → Bool) :
    residue c bits = residueEquiv c.q
      (modMap (2 ^ c.residueWidth) c.q (bitsEquiv c.residueWidth bits)) := by
  apply ZMod.val_injective c.q
  simp [residue, residueEquiv, modMap, bitsEquiv, ZMod.val_natCast]

theorem actualResidueLaw_eq (c : Config) :
    actualResidueLaw c = (moduloLaw (2 ^ c.residueWidth) c.q).map (residueEquiv c.q) := by
  rw [← uniform_bits_modulo c.residueWidth c.q, map_map]
  unfold actualResidueLaw
  congr 1
  exact funext (residue_eq_modulo c)

theorem actualResidueLaw_totalVariation (c : Config) :
    totalVariation (actualResidueLaw c) (uniform (ZMod c.q)) =
      (2 ^ c.residueWidth % c.q : Nat) *
        ((c.q : ℝ) - (2 ^ c.residueWidth % c.q : Nat)) /
          (c.q * (2 ^ c.residueWidth : Nat)) := by
  rw [actualResidueLaw_eq, ← uniform_map_equiv (residueEquiv c.q),
    totalVariation_map_equiv, moduloLaw_totalVariation]

/-- A bit-length slack of 2n bounds the modulo distance by 2^(-2n-2). -/
theorem moduloLaw_slack_bound (q b n : Nat) [NeZero q] (hq : q ≤ 2 ^ b) :
    totalVariation (moduloLaw (2 ^ (b + 2 * n)) q) (uniform (Fin q)) ≤
      ((2 : ℝ) ^ (2 * n + 2))⁻¹ := by
  have hqr : (q : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hq
  have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ (b + 2 * n) := by positivity
  calc
    _ ≤ (q : ℝ) / (4 * (2 ^ (b + 2 * n) : Nat)) :=
      moduloLaw_totalVariation_le _ _
    _ = (q : ℝ) / (4 * (2 : ℝ) ^ (b + 2 * n)) := by norm_cast
    _ ≤ (2 : ℝ) ^ b / (4 * (2 : ℝ) ^ (b + 2 * n)) :=
      div_le_div_of_nonneg_right hqr hpos.le
    _ = ((2 : ℝ) ^ (2 * n + 2))⁻¹ := by
      rw [pow_add, pow_add]
      norm_num
      field_simp

/-- The original residue width bounds one actual residue sample. -/
theorem actualResidueLaw_bound (c : Config) (hq : c.q ≤ 2 ^ c.bq) :
    totalVariation (actualResidueLaw c) (uniform (ZMod c.q)) ≤
      ((2 : ℝ) ^ (2 * c.n + 2))⁻¹ := by
  rw [actualResidueLaw_eq, ← uniform_map_equiv (residueEquiv c.q),
    totalVariation_map_equiv]
  exact moduloLaw_slack_bound c.q c.bq c.n hq

theorem compiler_residue_bias (p : Compiler.Parameters) :
    totalVariation (actualResidueLaw (Config.ofCompiler p))
      (uniform (ZMod (Config.ofCompiler p).q)) ≤
      ((2 : ℝ) ^ (2 * p.n + 2))⁻¹ :=
  actualResidueLaw_bound (Config.ofCompiler p)
    (Nat.le_of_lt (Compiler.parameter_q_dyadic p))

noncomputable def actualFixedWeightLaw (c : Config) : FiniteRealLaw (Fin c.m → Bool) :=
  (uniform (Fin c.rankWidth → Bool)).map
    (fun bits => unrank c.m c.h (bitsNat bits % c.m.choose c.h))

theorem actualFixedWeightLaw_eq (c : Config) :
    actualFixedWeightLaw c =
      letI : NeZero (c.m.choose c.h) := ⟨Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self _ _))⟩
      (moduloLaw (2 ^ c.rankWidth) (c.m.choose c.h)).map
        (fun r => unrank c.m c.h r.val) := by
  let : NeZero (c.m.choose c.h) := ⟨Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self _ _))⟩
  rw [← uniform_bits_modulo c.rankWidth (c.m.choose c.h), map_map]
  rfl

/-- The actual fixed-weight sampler is close to the genuine uniform subset law. -/
theorem actualFixedWeightLaw_bound (c : Config) :
    totalVariation (actualFixedWeightLaw c)
      (fixedWeightLaw c.m c.h (Nat.div_le_self _ _)) ≤
      ((2 : ℝ) ^ (2 * c.n + 2))⁻¹ := by
  let : NeZero (c.m.choose c.h) := ⟨Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self _ _))⟩
  rw [actualFixedWeightLaw_eq, ← uniform_unrank_vectors c.m c.h (Nat.div_le_self _ _)]
  apply (totalVariation_map_le _ _ (fun r : Fin (c.m.choose c.h) => unrank c.m c.h r.val)).trans
  exact moduloLaw_slack_bound (c.m.choose c.h) (Nat.clog 2 (c.m.choose c.h)) c.n
    (Nat.le_pow_clog (by decide) _)

end NuSeal.ModuloSampler
