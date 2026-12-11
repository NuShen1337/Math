import MathlibImports

/-!
Exact source-parameter arithmetic. This file intentionally does not assert
primality, a cryptographic assumption, or an efficient implementation theorem.
All divisions below are exact integer operations.
-/
namespace NuSeal

/-- Ceiling division by a positive natural denominator. -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

/-- For positive H, the unique binary length with 2^(h-1) ≤ H < 2^h. -/
def bitLength (H : Nat) : Nat := H.log2 + 1

/-- Original strict-width rule, for positive H and f. -/
def sourceWidth (H f : Nat) : Nat := ceilDiv (bitLength H) (6 * f)

theorem ceilDiv_le_iff (a d e : Nat) (hd : 0 < d) :
    ceilDiv a d ≤ e ↔ a ≤ d * e := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul hd, Nat.mul_comm e d]
  omega

theorem bitLength_le_iff (H t : Nat) (hH : 0 < H) :
    bitLength H ≤ t ↔ H < 2 ^ t := by
  unfold bitLength
  have h := Nat.log2_lt (Nat.ne_of_gt hH) (k := t)
  omega

/-- The ceiling formula is exactly equivalent to the strict exponential rule. -/
theorem sourceWidth_le_iff (H f e : Nat) (hH : 0 < H) (hf : 0 < f) :
    sourceWidth H f ≤ e ↔ H < 2 ^ (6 * f * e) := by
  unfold sourceWidth
  rw [ceilDiv_le_iff _ _ _ (by omega)]
  exact bitLength_le_iff H _ hH

theorem sourceWidth_pos (H f : Nat) (hH : 0 < H) (hf : 0 < f) :
    0 < sourceWidth H f := by
  have h := sourceWidth_le_iff H f 0 hH hf
  simp only [Nat.mul_zero, Nat.pow_zero] at h
  omega

/-- A minimum theorem, including the lower positive-width side condition. -/
theorem sourceWidth_is_minimum (H f : Nat) (hH : 0 < H) (hf : 0 < f) :
    0 < sourceWidth H f ∧ H < 2 ^ (6 * f * sourceWidth H f) ∧
      ∀ e : Nat, 0 < e → H < 2 ^ (6 * f * e) → sourceWidth H f ≤ e := by
  exact ⟨sourceWidth_pos H f hH hf,
    (sourceWidth_le_iff H f _ hH hf).mp (Nat.le_refl _),
    fun e _ he => (sourceWidth_le_iff H f e hH hf).mpr he⟩

theorem sourceWidth_previous_fails (H f : Nat) (hH : 0 < H) (hf : 0 < f) :
    2 ^ (6 * f * (sourceWidth H f - 1)) ≤ H := by
  have hp := sourceWidth_pos H f hH hf
  have he := sourceWidth_le_iff H f (sourceWidth H f - 1) hH hf
  omega

/-- Data, not an assertion that prime search or multiplicative order was checked. -/
structure SourceParameters where
  N : Nat
  q : Nat
  f : Nat

def SourceParameters.k (p : SourceParameters) : Nat := 2 * p.N ^ 2
def SourceParameters.n (p : SourceParameters) : Nat := 512 * p.N ^ 2
def SourceParameters.crtCount (p : SourceParameters) : Nat := 256 / p.f
def SourceParameters.precision (p : SourceParameters) : Nat := p.n + 20
def SourceParameters.threshold (p : SourceParameters) : Nat :=
  8 * p.crtCount * p.q ^ (p.k * p.f) * 2 ^ (2 * p.precision)
def SourceParameters.width (p : SourceParameters) : Nat :=
  sourceWidth p.threshold p.f
def SourceParameters.coefficientCount (p : SourceParameters) : Nat := 256 * p.width

theorem source_dimension_identity (p : SourceParameters) : p.n = 256 * p.k := by
  simp [SourceParameters.n, SourceParameters.k]
  omega

/-- Exact ceiling square root, implemented by integer floor square root. -/
def ceilSqrt (a : Nat) : Nat := if a = 0 then 0 else Nat.sqrt (a - 1) + 1

theorem ceilSqrt_le_iff (a b : Nat) : ceilSqrt a ≤ b ↔ a ≤ b ^ 2 := by
  by_cases ha : a = 0
  · simp [ceilSqrt, ha]
  · have h := Nat.sqrt_lt' (m := a - 1) (n := b)
    simp only [ceilSqrt, ha, ite_false]
    omega

theorem ceilSqrt_square_upper (a : Nat) : a ≤ ceilSqrt a ^ 2 :=
  (ceilSqrt_le_iff a _).mp (Nat.le_refl _)

theorem ceilSqrt_pos (a : Nat) (ha : 0 < a) : 0 < ceilSqrt a := by
  simp [ceilSqrt, Nat.ne_of_gt ha]

theorem ceilSqrt_previous_square (a : Nat) (ha : 0 < a) :
    (ceilSqrt a - 1) ^ 2 < a := by
  have h := Nat.sqrt_le' (a - 1)
  simp only [ceilSqrt, Nat.ne_of_gt ha, ite_false, Nat.add_sub_cancel]
  omega

/-- The square-bracket certificate uniquely determines the ceiling root. -/
theorem ceilSqrt_eq_iff (a b : Nat) (ha : 0 < a) :
    ceilSqrt a = b ↔ 0 < b ∧ (b - 1) ^ 2 < a ∧ a ≤ b ^ 2 := by
  constructor
  · intro h
    subst b
    exact ⟨ceilSqrt_pos a ha, ceilSqrt_previous_square a ha, ceilSqrt_square_upper a⟩
  · rintro ⟨hb, hlo, hhi⟩
    have hu := (ceilSqrt_le_iff a b).mpr hhi
    have hl := ceilSqrt_le_iff a (b - 1)
    omega

/-- ceil(sqrt(N / 16)) without floating-point or real-number operations. -/
def sourceRstar (N : Nat) : Nat := ceilSqrt (ceilDiv N 16)

theorem sourceRstar_le_iff (N r : Nat) :
    sourceRstar N ≤ r ↔ N ≤ 16 * r ^ 2 := by
  unfold sourceRstar
  rw [ceilSqrt_le_iff, ceilDiv_le_iff _ _ _ (by decide)]

def sourceScale (B R : Nat) : Nat := ceilDiv (3 * B) (4 * R)

theorem sourceScale_le_budget (B R : Nat) (hR : 0 < R) :
    sourceScale B R ≤ B := by
  unfold sourceScale
  rw [ceilDiv_le_iff _ _ _ (by omega)]
  have h := Nat.mul_le_mul_right B (show 3 ≤ 4 * R by omega)
  simpa using h

def SourceParameters.radius (p : SourceParameters) : Nat :=
  ceilSqrt (1024 * p.coefficientCount)

def SourceParameters.rstar (p : SourceParameters) : Nat := sourceRstar p.N

def SourceParameters.scale (p : SourceParameters) : Nat :=
  sourceScale p.radius p.rstar

/-- The displayed original budget bounds imply both lifting inequalities.
This theorem does not assume the lifting inequalities themselves. -/
theorem budget_implies_nonwrap (n q B F r : Int)
    (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hrn : r ≤ n) (hBbound : 4 * B < 11 * n)
    (hFbound : F ≤ B) (hqbound : 16 * n ^ 2 < q) :
    0 < q ∧ (F + 1) * B < q ∧ r * B + 1 < q := by
  have hB3 : B ≤ 3 * n := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hn2 : n ≤ n * n := by nlinarith
  have hBB := mul_le_mul hB3 hB3 hB (by linarith : 0 ≤ 3 * n)
  have hFB := mul_le_mul_of_nonneg_right hFbound hB
  have hrB := mul_le_mul hrn hB3 hB hn0
  constructor
  · nlinarith [sq_nonneg n]
  constructor <;> nlinarith

/-- Small, exact arithmetic checks; these are not security experiments. -/
theorem minimum_index_radius_certificate : ceilSqrt (1024 * 1005056) = 32081 := by
  apply (ceilSqrt_eq_iff _ _ (by norm_num)).mpr
  norm_num

theorem minimum_index_rounding_certificate :
    ceilDiv 1507374 (6 * 64) = 3926 ∧ sourceRstar 16 = 1 ∧
    sourceScale 32081 1 = 24061 := by
  norm_num [ceilDiv, sourceRstar, ceilSqrt, sourceScale, Nat.sqrt]

/-- A direct lower-width bound from the original threshold, without logarithms. -/
theorem sourceWidth_gt_twice_k (k f q s precision : Nat)
    (hk : 0 < k) (hf : 0 < f) (hs : 0 < s) (hq : 2 ^ 12 < q) :
    2 * k < sourceWidth (8 * s * q ^ (k * f) * 2 ^ (2 * precision)) f := by
  let H := 8 * s * q ^ (k * f) * 2 ^ (2 * precision)
  have hq0 : 0 < q := by omega
  have hH : 0 < H := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hq0)) (Nat.two_pow_pos _)
  have hpow := Nat.pow_lt_pow_left hq (Nat.ne_of_gt (Nat.mul_pos hk hf))
  rw [← pow_mul] at hpow
  have hfac : q ^ (k * f) ≤ 8 * s * q ^ (k * f) := by
    have h := Nat.mul_le_mul (show 1 ≤ 8 * s by omega) (Nat.le_refl (q ^ (k * f)))
    simpa using h
  have hfac2 : 8 * s * q ^ (k * f) ≤ H := by
    have h := Nat.mul_le_mul (Nat.le_refl (8 * s * q ^ (k * f)))
      (Nat.one_le_two_pow (n := 2 * precision))
    simpa [H] using h
  have hwidth := (sourceWidth_le_iff H f (sourceWidth H f) hH hf).mp (Nat.le_refl _)
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (lt_trans (lt_of_lt_of_le hpow (le_trans hfac hfac2)) hwidth)
  have hid : 12 * (k * f) = (6 * f) * (2 * k) := by ring
  rw [hid] at hexp
  exact Nat.lt_of_mul_lt_mul_left hexp

end NuSeal
