import Theoretical.Transfer.Parameters

/-!
A uniform budget bound for the exact source parameters, without real logarithms.
The prime-search interval and the order range are explicit arithmetic hypotheses;
no primality, least-prime, or multiplicative-order computation is asserted here.
The proof uses a deliberately generous dyadic estimate, so it also applies when
N is not a power of two.
-/
namespace NuSeal

/-- An elementary uniform estimate used in place of real logarithms. -/
theorem quadratic_lt_two_pow (t : Nat) (ht : 256 ≤ t) :
    8388608 * t ^ 2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have hstep : 8388608 * (t + 1) ^ 2 ≤ 2 * (8388608 * t ^ 2) := by
      nlinarith [Nat.mul_le_mul_left t ht]
    calc
      8388608 * (t + 1) ^ 2 ≤ 2 * (8388608 * t ^ 2) := hstep
      _ < 2 * 2 ^ t := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (t + 1) := by rw [pow_succ]; omega

/-- The stipulated prime-search upper endpoint implies this coarse bit bound. -/
theorem source_modulus_lt_dyadic (p : SourceParameters)
    (hN : 16 ≤ p.N) (hq : p.q < 32 * p.n ^ 2) :
    p.q < 2 ^ (p.N ^ 2) := by
  have hN2 : 256 ≤ p.N ^ 2 := by nlinarith
  have heq : 32 * p.n ^ 2 = 8388608 * (p.N ^ 2) ^ 2 := by
    simp only [SourceParameters.n]
    ring
  exact lt_trans (by simpa only [heq] using hq) (quadratic_lt_two_pow _ hN2)

/-- A whole-family bound derived from the strict threshold/minimum-width rule. -/
theorem source_width_le_twice_fourth (p : SourceParameters)
    (hN : 16 ≤ p.N) (hf : 0 < p.f) (hfmax : p.f ≤ 256)
    (hqpos : 0 < p.q) (hq : p.q < 32 * p.n ^ 2) :
    p.width ≤ 2 * p.N ^ 4 := by
  have hN2 : 256 ≤ p.N ^ 2 := by nlinarith
  have hs : 0 < p.crtCount := by
    exact Nat.div_pos hfmax hf
  have hsmax : p.crtCount ≤ 256 := Nat.div_le_self _ _
  have hthreshold : 0 < p.threshold := by
    unfold SourceParameters.threshold
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hqpos)) (Nat.two_pow_pos _)
  apply (sourceWidth_le_iff p.threshold p.f (2 * p.N ^ 4) hthreshold hf).mpr
  have hqpow : p.q ^ (p.k * p.f) < (2 ^ (p.N ^ 2)) ^ (p.k * p.f) := by
    apply Nat.pow_lt_pow_left (source_modulus_lt_dyadic p hN hq)
    have hk : 0 < p.k :=
      Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact Nat.ne_of_gt (Nat.mul_pos hk hf)
  have hfac : 8 * p.crtCount ≤ 2 ^ 11 := by norm_num; omega
  have hfirst : 8 * p.crtCount * p.q ^ (p.k * p.f) <
      2 ^ 11 * (2 ^ (p.N ^ 2)) ^ (p.k * p.f) := by
    have hleft := Nat.mul_lt_mul_of_pos_left hqpow (show 0 < 8 * p.crtCount by omega)
    exact lt_of_lt_of_le hleft (Nat.mul_le_mul_right _ hfac)
  have htotal : p.threshold < 2 ^ (11 + p.N ^ 2 * (p.k * p.f) + 2 * p.precision) := by
    have hh := Nat.mul_lt_mul_of_pos_right hfirst (Nat.two_pow_pos (2 * p.precision))
    simpa only [SourceParameters.threshold, ← pow_mul, ← pow_add] using hh
  have hexp : 11 + p.N ^ 2 * (p.k * p.f) + 2 * p.precision ≤
      6 * p.f * (2 * p.N ^ 4) := by
    have hsq : 256 * p.N ^ 2 ≤ (p.N ^ 2) ^ 2 := by
      nlinarith [Nat.mul_le_mul_left (p.N ^ 2) hN2]
    have hfour : (p.N ^ 2) ^ 2 ≤ p.f * (p.N ^ 2) ^ 2 := by
      have h := Nat.mul_le_mul_right ((p.N ^ 2) ^ 2) (show 1 ≤ p.f by omega)
      simpa using h
    simp only [SourceParameters.k, SourceParameters.precision, SourceParameters.n]
    nlinarith
  exact lt_of_lt_of_le htotal (Nat.pow_le_pow_right (by decide) hexp)

/-- The exact ceiling-root radius is at most twice the source dimension. -/
theorem source_radius_le_twice_dimension (p : SourceParameters)
    (hN : 16 ≤ p.N) (hf : 0 < p.f) (hfmax : p.f ≤ 256)
    (hqpos : 0 < p.q) (hq : p.q < 32 * p.n ^ 2) :
    p.radius ≤ 2 * p.n := by
  apply (ceilSqrt_le_iff _ _).mpr
  have hw := source_width_le_twice_fourth p hN hf hfmax hqpos hq
  simp only [SourceParameters.coefficientCount, SourceParameters.n]
  nlinarith

/-- In particular, the original strict budget bound holds throughout the family. -/
theorem source_radius_budget (p : SourceParameters)
    (hN : 16 ≤ p.N) (hf : 0 < p.f) (hfmax : p.f ≤ 256)
    (hqpos : 0 < p.q) (hq : p.q < 32 * p.n ^ 2) :
    4 * p.radius < 11 * p.n := by
  have h := source_radius_le_twice_dimension p hN hf hfmax hqpos hq
  have hn : 0 < p.n :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  omega

/-- The square-root normalization denominator is positive for every source index. -/
theorem source_rstar_pos (p : SourceParameters) (hN : 16 ≤ p.N) :
    0 < p.rstar := by
  have h := sourceRstar_le_iff p.N 0
  norm_num at h
  change 0 < sourceRstar p.N
  omega

/-- Both original lifting inequalities, now obtained from exact family parameters.
Only the stated prime-search interval and order range remain arithmetic inputs. -/
theorem source_family_nonwrap (p : SourceParameters)
    (hN : 16 ≤ p.N) (hf : 0 < p.f) (hfmax : p.f ≤ 256)
    (hqlo : 16 * p.n ^ 2 < p.q) (hqhi : p.q < 32 * p.n ^ 2)
    (r : Nat) (hr : r ≤ p.n) :
    0 < (p.q : Int) ∧
      ((p.scale : Int) + 1) * p.radius < p.q ∧
      (r : Int) * p.radius + 1 < p.q := by
  have hqpos : 0 < p.q := by omega
  have hB := source_radius_budget p hN hf hfmax hqpos hqhi
  have hF : p.scale ≤ p.radius :=
    sourceScale_le_budget _ _ (source_rstar_pos p hN)
  have hn : 1 ≤ p.n := by unfold SourceParameters.n; nlinarith
  apply budget_implies_nonwrap (p.n : Int) p.q p.radius p.scale r
  · exact_mod_cast hn
  · exact Int.natCast_nonneg _
  · exact_mod_cast hr
  · exact_mod_cast hB
  · exact_mod_cast hF
  · exact_mod_cast hqlo

end NuSeal
