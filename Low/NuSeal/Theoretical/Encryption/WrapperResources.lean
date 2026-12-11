import Theoretical.Transfer.FiniteMain

/-!
# Exact original extraction schedule and polynomial count bounds

The parameter in these bounds is the original numeric security index `N`.
All threshold coefficients and exponents are fixed before choosing `N`.
These are counts and arithmetic bounds, not proofs that arbitrary semantic
kernels admit polynomial-time implementations.
-/
namespace NuSeal.WrapperResources

/-- A fixed inverse polynomial, represented by exact rational arithmetic. -/
def inverseThreshold (C d N : Nat) : ℚ := 1 / (C * (N + 1) ^ d : Nat)

theorem inverseThreshold_pos (C d N : Nat) (hC : 0 < C) :
    0 < inverseThreshold C d N := by
  unfold inverseThreshold
  positivity

/-- Every original batch has this many independently sampled query answers. -/
def sampleCount (N payload witness : Nat) (a0 : ℚ) : Nat :=
  PublicExtraction.samplesPerQuery payload witness a0 (N + 2)

/-- Two baselines and one probe per witness coordinate, with no omitted calls. -/
def queryCount (N payload witness : Nat) (a0 : ℚ) : Nat :=
  (witness + 2) * sampleCount N payload witness a0

/-- For these thresholds the rational expression inside the prescribed ceiling
is already integral. The ceiling has not been replaced by a larger schedule. -/
theorem sampleCount_inverseThreshold (N payload witness C d : Nat) (hC : 0 < C) :
    sampleCount N payload witness (inverseThreshold C d N) =
      8 * (C * (N + 1) ^ d) ^ 2 * nextPowerOfTwo payload ^ 2 *
        (N + 2 + probeBudgetBits (witness + 2)) := by
  have hc : (C : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hn : ((N : ℚ) + 1) ≠ 0 := by positivity
  have hj : (nextPowerOfTwo payload : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (nextPowerOfTwo_pos payload))
  unfold sampleCount PublicExtraction.samplesPerQuery extractorSampleCount
    orientedThreshold inverseThreshold
  have heq :
      32 / (2 * (1 / (C * (N + 1) ^ d : Nat)) / (nextPowerOfTwo payload : ℚ)) ^ 2 *
          ((N + 2 : Nat) + (probeBudgetBits (witness + 2) : ℚ)) =
        (8 * (C * (N + 1) ^ d) ^ 2 * nextPowerOfTwo payload ^ 2 *
          (N + 2 + probeBudgetBits (witness + 2)) : Nat) := by
    push_cast
    field_simp
    ring
  rw [heq]
  exact Nat.ceil_natCast _

/-- The exact prescribed repetition ceiling, not a new repetition parameter. -/
theorem repetitionCount_inverseThreshold (N ell C d : Nat) (hC : 0 < C) :
    FiniteMain.Algorithms.repetitionCount ell (inverseThreshold C d N) =
      16 * isolationMenuLength ell * (C * (N + 1) ^ d) := by
  have hc : (C : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hn : ((N : ℚ) + 1) ≠ 0 := by positivity
  unfold FiniteMain.Algorithms.repetitionCount inverseThreshold
  have heq : 16 * (isolationMenuLength ell : ℚ) / (1 / (C * (N + 1) ^ d : Nat)) =
      (16 * isolationMenuLength ell * (C * (N + 1) ^ d) : Nat) := by
    push_cast
    field_simp
  rw [heq]
  exact Nat.ceil_natCast _

theorem nextPowerOfTwo_le_twice_add_one (a : Nat) :
    nextPowerOfTwo a ≤ 2 * (a + 1) := by
  by_cases ha : a = 0
  · simp [ha, nextPowerOfTwo]
  · have h := pow_clog_lt_twice a (by omega)
    unfold nextPowerOfTwo
    omega

theorem probeBudgetBits_le_twice (m : Nat) : probeBudgetBits m ≤ 2 * m + 1 := by
  unfold probeBudgetBits bitLength
  have h := Nat.log2_le_self (2 * m - 1)
  omega

/-- A sharper coarse estimate, sufficient to remove all logarithms. -/
theorem probeBudgetBits_le_twice_of_pos (m : Nat) (hm : 0 < m) :
    probeBudgetBits m ≤ 2 * m := by
  unfold probeBudgetBits bitLength
  have h := Nat.log2_le_self (2 * m - 1)
  omega

/-- Fixed monomial majorants are an arithmetic notion. They contain no
execution-time or realizability assertion about semantic algorithms. -/
structure Monomial where
  coefficient : Nat
  degree : Nat
  deriving DecidableEq

def Monomial.eval (p : Monomial) (N : Nat) : Nat := p.coefficient * (N + 1) ^ p.degree

def Monomial.const (C : Nat) : Monomial := ⟨C, 0⟩
def Monomial.add (p q : Monomial) : Monomial :=
  ⟨p.coefficient + q.coefficient, max p.degree q.degree⟩
def Monomial.mul (p q : Monomial) : Monomial :=
  ⟨p.coefficient * q.coefficient, p.degree + q.degree⟩
def Monomial.comp (p q : Monomial) : Monomial :=
  ⟨p.coefficient * (q.coefficient + 1) ^ p.degree, q.degree * p.degree⟩

@[simp] theorem Monomial.eval_const (C N : Nat) : (const C).eval N = C := by
  simp [const, eval]

theorem Monomial.eval_add (p q : Monomial) (N : Nat) :
    p.eval N + q.eval N ≤ (p.add q).eval N := by
  have hp := Nat.pow_le_pow_right (by omega : 0 < N + 1) (Nat.le_max_left p.degree q.degree)
  have hq := Nat.pow_le_pow_right (by omega : 0 < N + 1) (Nat.le_max_right p.degree q.degree)
  unfold eval add
  nlinarith [Nat.mul_le_mul_left p.coefficient hp, Nat.mul_le_mul_left q.coefficient hq]

@[simp] theorem Monomial.eval_mul (p q : Monomial) (N : Nat) :
    (p.mul q).eval N = p.eval N * q.eval N := by
  simp only [mul, eval, pow_add]
  ring

/-- Composition includes the inner clock's `+1` and works even at degree zero. -/
theorem Monomial.eval_comp (p q : Monomial) (N : Nat) :
    p.eval (q.eval N) ≤ (p.comp q).eval N := by
  have h1 : 1 ≤ (N + 1) ^ q.degree := Nat.one_le_pow _ _ (by omega)
  have hb : q.eval N + 1 ≤ (q.coefficient + 1) * (N + 1) ^ q.degree := by
    unfold eval
    nlinarith
  calc
    p.eval (q.eval N) ≤ p.coefficient * ((q.coefficient + 1) * (N + 1) ^ q.degree) ^ p.degree := by
      unfold eval
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = (p.comp q).eval N := by simp [comp, eval, mul_pow, pow_mul, Nat.mul_assoc]

theorem Monomial.eval_mono (p : Monomial) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- Uniform fixed coefficients and degree, independent of the source instance. -/
def PolynomiallyBounded (f : Nat → Nat) : Prop := ∃ p : Monomial, ∀ N, f N ≤ p.eval N

theorem polynomiallyBounded_const (C : Nat) : PolynomiallyBounded (fun _ => C) :=
  ⟨Monomial.const C, fun N => by simp⟩

theorem polynomiallyBounded_add {f g : Nat → Nat}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun N => f N + g N) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.add q, fun N => (Nat.add_le_add (hp N) (hq N)).trans (p.eval_add q N)⟩

theorem polynomiallyBounded_mul {f g : Nat → Nat}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun N => f N * g N) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.mul q, fun N => by simpa using Nat.mul_le_mul (hp N) (hq N)⟩

theorem polynomiallyBounded_comp {f g : Nat → Nat}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun N => f (g N)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p.comp q, fun N => (hp (g N)).trans ((p.eval_mono (hq N)).trans (p.eval_comp q N))⟩

theorem polynomiallyBounded_of_le {f g : Nat → Nat}
    (hg : PolynomiallyBounded g) (hfg : ∀ N, f N ≤ g N) : PolynomiallyBounded f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun N => (hfg N).trans (hp N)⟩

/-- A constant can be absorbed in a monomial without changing its degree. -/
theorem add_constant_le_monomial (N value C d b : Nat)
    (h : value ≤ C * (N + 1) ^ d) :
    value + b ≤ (C + b) * (N + 1) ^ d := by
  have h1 : 1 ≤ (N + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- An explicit fixed monomial for the exact §8.4 batch size. -/
def sampleEnvelope (Ca da Cp dp Cw dw : Nat) : Monomial :=
  ⟨32 * Ca ^ 2 * (Cp + 1) ^ 2 * (2 * Cw + 6),
    2 * da + 2 * dp + max 1 dw⟩

def queryEnvelope (Ca da Cp dp Cw dw : Nat) : Monomial :=
  (Monomial.mk (Cw + 2) dw).mul (sampleEnvelope Ca da Cp dp Cw dw)

def repetitionEnvelope (Ce de Cl dl : Nat) : Monomial :=
  ⟨32 * (Cl + 1) * Ce, dl + de⟩

theorem sampleCount_le_monomial (N payload witness Ca da Cp dp Cw dw : Nat)
    (hCa : 0 < Ca) (hp : payload ≤ Cp * (N + 1) ^ dp)
    (hw : witness ≤ Cw * (N + 1) ^ dw) :
    sampleCount N payload witness (inverseThreshold Ca da N) ≤
      (sampleEnvelope Ca da Cp dp Cw dw).eval N := by
  have hJ : nextPowerOfTwo payload ≤ 2 * ((Cp + 1) * (N + 1) ^ dp) :=
    (nextPowerOfTwo_le_twice_add_one payload).trans
      (Nat.mul_le_mul_left 2 (add_constant_le_monomial N payload Cp dp 1 hp))
  have hb := probeBudgetBits_le_twice_of_pos (witness + 2) (by omega)
  have hnp : N + 1 ≤ (N + 1) ^ max 1 dw := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0 < N + 1) (Nat.le_max_left 1 dw)
  have hwp : (N + 1) ^ dw ≤ (N + 1) ^ max 1 dw :=
    Nat.pow_le_pow_right (by omega : 0 < N + 1) (Nat.le_max_right 1 dw)
  have h1 : 1 ≤ (N + 1) ^ max 1 dw := Nat.one_le_pow _ _ (by omega)
  have hW : witness ≤ Cw * (N + 1) ^ max 1 dw :=
    hw.trans (Nat.mul_le_mul_left _ hwp)
  have hK : N + 2 + probeBudgetBits (witness + 2) ≤
      (2 * Cw + 6) * (N + 1) ^ max 1 dw := by nlinarith
  rw [sampleCount_inverseThreshold N payload witness Ca da hCa]
  calc
    _ ≤ 8 * (Ca * (N + 1) ^ da) ^ 2 *
        (2 * ((Cp + 1) * (N + 1) ^ dp)) ^ 2 *
        ((2 * Cw + 6) * (N + 1) ^ max 1 dw) := by gcongr
    _ = (sampleEnvelope Ca da Cp dp Cw dw).eval N := by
      simp only [sampleEnvelope, Monomial.eval, pow_add, mul_pow, ← pow_mul]
      rw [Nat.mul_comm 2 da, Nat.mul_comm 2 dp]
      ring

theorem queryCount_le_monomial (N payload witness Ca da Cp dp Cw dw : Nat)
    (hCa : 0 < Ca) (hp : payload ≤ Cp * (N + 1) ^ dp)
    (hw : witness ≤ Cw * (N + 1) ^ dw) :
    queryCount N payload witness (inverseThreshold Ca da N) ≤
      (queryEnvelope Ca da Cp dp Cw dw).eval N := by
  have hs := sampleCount_le_monomial N payload witness Ca da Cp dp Cw dw hCa hp hw
  have hw' := add_constant_le_monomial N witness Cw dw 2 hw
  unfold queryCount queryEnvelope
  rw [Monomial.eval_mul]
  exact Nat.mul_le_mul hw' hs

theorem repetitionCount_le_monomial (N ell Ce de Cl dl : Nat)
    (hCe : 0 < Ce) (hl : ell ≤ Cl * (N + 1) ^ dl) :
    FiniteMain.Algorithms.repetitionCount ell (inverseThreshold Ce de N) ≤
      (repetitionEnvelope Ce de Cl dl).eval N := by
  have hl' := add_constant_le_monomial N ell Cl dl 1 hl
  have hJ : isolationMenuLength ell ≤ 2 * ((Cl + 1) * (N + 1) ^ dl) := by
    have h := pow_clog_lt_twice (ell + 1) (by omega)
    change 2 ^ Nat.clog 2 (ell + 1) ≤ _
    omega
  rw [repetitionCount_inverseThreshold N ell Ce de hCe]
  calc
    _ ≤ 16 * (2 * ((Cl + 1) * (N + 1) ^ dl)) * (Ce * (N + 1) ^ de) := by gcongr
    _ = (repetitionEnvelope Ce de Cl dl).eval N := by
      simp only [repetitionEnvelope, Monomial.eval, pow_add]
      ring

/-- Uniform polynomial query count, with a completely fixed threshold. -/
theorem queryCount_polynomiallyBounded (payload witness : Nat → Nat) (Ca da : Nat)
    (hCa : 0 < Ca) (hp : PolynomiallyBounded payload) (hw : PolynomiallyBounded witness) :
    PolynomiallyBounded (fun N => queryCount N (payload N) (witness N)
      (inverseThreshold Ca da N)) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨w, hw⟩ := hw
  exact ⟨queryEnvelope Ca da p.coefficient p.degree w.coefficient w.degree,
    fun N => queryCount_le_monomial N _ _ _ _ _ _ _ _ hCa (hp N) (hw N)⟩

theorem repetitionCount_polynomiallyBounded (ell : Nat → Nat) (Ce de : Nat)
    (hCe : 0 < Ce) (hl : PolynomiallyBounded ell) :
    PolynomiallyBounded (fun N => FiniteMain.Algorithms.repetitionCount (ell N)
      (inverseThreshold Ce de N)) := by
  obtain ⟨l, hl⟩ := hl
  exact ⟨repetitionEnvelope Ce de l.coefficient l.degree,
    fun N => repetitionCount_le_monomial N _ _ _ _ _ hCe (hl N)⟩

/-- The original source encoding supplies the isolation length hypothesis. -/
theorem original_repetitionCount_le_monomial (N : Nat) (hN : 16 ≤ N)
    (Ce de : Nat) (hCe : 0 < Ce) :
    FiniteMain.Algorithms.repetitionCount (SourcePaddingCircuit.originalLength N hN)
      (inverseThreshold Ce de N) ≤ (repetitionEnvelope Ce de 1280 3).eval N :=
  repetitionCount_le_monomial N _ Ce de 1280 3 hCe
    (SourcePaddingCircuit.originalLength_le_monomial N hN)

end NuSeal.WrapperResources
