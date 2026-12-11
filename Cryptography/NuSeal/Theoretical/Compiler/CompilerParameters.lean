import Theoretical.Transfer.ParameterGenerator
import Theoretical.Probability.IsolationMenu
import Theoretical.Compiler.CompilerPins

/-!
# Exact original compiler generator and capacity

These are the original §4.2 parameters for arbitrary actual variable and clause
counts. The modulus is the genuine least prime, and the degree is its actual
multiplicative order modulo 512. All integer width and radius formulas are
unchanged. These mathematical definitions do not claim an executable prime
search or a polynomial bit-complexity implementation.
-/
namespace NuSeal.Compiler

/-- Public input size and the actual counts in the fixed NAND-to-CNF graph. -/
structure Parameters where
  N : Nat
  v : Nat
  c : Nat

def Parameters.t (p : Parameters) : Nat := p.v + 2 * p.c
def Parameters.T (p : Parameters) : Nat := p.t + p.c + 1
def Parameters.inputBound (p : Parameters) : Nat := max p.N (2 ^ 20 * p.T ^ 2)
def Parameters.b (p : Parameters) : Nat := Nat.clog 2 p.inputBound
def Parameters.n (p : Parameters) : Nat := nextPowerOfTwo p.inputBound
def Parameters.k (p : Parameters) : Nat := p.n / 256
noncomputable def Parameters.q (p : Parameters) : Nat := leastPrimeAbove (16 * p.n ^ 2)

theorem parameter_T_pos (p : Parameters) : 0 < p.T := by simp [Parameters.T]

theorem parameter_n_eq_two_pow (p : Parameters) : p.n = 2 ^ p.b := rfl

theorem parameter_input_bound (p : Parameters) :
    p.N ≤ p.n ∧ 2 ^ 20 * p.T ^ 2 ≤ p.n := by
  have h := le_nextPowerOfTwo p.inputBound
  have hleft := le_max_left p.N (2 ^ 20 * p.T ^ 2)
  have hright := le_max_right p.N (2 ^ 20 * p.T ^ 2)
  exact ⟨le_trans hleft h, le_trans hright h⟩

theorem parameter_n_min (p : Parameters) : 2 ^ 20 ≤ p.n := by
  have h := (parameter_input_bound p).2
  have ht := parameter_T_pos p
  nlinarith

theorem parameter_b_min (p : Parameters) : 20 ≤ p.b := by
  have h := parameter_n_min p
  rw [parameter_n_eq_two_pow] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem parameter_n_pos (p : Parameters) : 0 < p.n := nextPowerOfTwo_pos _

theorem parameter_256_dvd_n (p : Parameters) : 256 ∣ p.n := by
  have h : 8 ≤ p.b := by have := parameter_b_min p; omega
  have hd : 2 ^ 8 ∣ 2 ^ p.b := pow_dvd_pow 2 h
  norm_num only [show 2 ^ 8 = 256 by norm_num] at hd
  simpa only [parameter_n_eq_two_pow] using hd

theorem parameter_dimension_identity (p : Parameters) : p.n = 256 * p.k := by
  exact (Nat.mul_div_cancel' (parameter_256_dvd_n p)).symm

theorem parameter_k_min (p : Parameters) : 4096 ≤ p.k := by
  have h := parameter_n_min p
  rw [parameter_dimension_identity] at h
  norm_num at h
  omega

theorem parameter_prime_minimum (p : Parameters) :
    p.q.Prime ∧ 16 * p.n ^ 2 < p.q ∧
      ∀ q : Nat, q.Prime → 16 * p.n ^ 2 < q → p.q ≤ q := by
  exact ⟨leastPrimeAbove_prime _, lt_leastPrimeAbove _, leastPrimeAbove_le _⟩

theorem parameter_prime_interval (p : Parameters) :
    16 * p.n ^ 2 < p.q ∧ p.q < 32 * p.n ^ 2 := by
  refine ⟨lt_leastPrimeAbove _, ?_⟩
  have hn := parameter_n_pos p
  have h := leastPrimeAbove_lt_twice (16 * p.n ^ 2) (by nlinarith)
  simpa only [Parameters.q, ← Nat.mul_assoc] using h

theorem parameter_q_coprime (p : Parameters) : p.q.Coprime 512 := by
  have hn := parameter_n_pos p
  have hlo := (parameter_prime_interval p).1
  have hodd : Odd p.q :=
    (parameter_prime_minimum p).1.eq_two_or_odd' |>.resolve_left (by nlinarith)
  have h := hodd.coprime_two_right.pow_right 9
  norm_num at h
  exact h

noncomputable def Parameters.primeUnit (p : Parameters) : (ZMod 512)ˣ :=
  ZMod.unitOfCoprime p.q (parameter_q_coprime p)
noncomputable def Parameters.f (p : Parameters) : Nat := orderOf p.primeUnit
noncomputable def Parameters.crtCount (p : Parameters) : Nat := 256 / p.f
def Parameters.precision (p : Parameters) : Nat := p.n + 20
noncomputable def Parameters.threshold (p : Parameters) : Nat :=
  8 * p.crtCount * p.q ^ (p.k * p.f) * 2 ^ (2 * p.precision)
noncomputable def Parameters.width (p : Parameters) : Nat := sourceWidth p.threshold p.f
noncomputable def Parameters.coefficientCount (p : Parameters) : Nat := 256 * p.width
noncomputable def Parameters.radius (p : Parameters) : Nat := ceilSqrt (1024 * p.coefficientCount)
noncomputable def Parameters.remainder (p : Parameters) : Nat := p.radius ^ 2 - p.t
noncomputable def Parameters.pinCount (p : Parameters) : Nat := (pinList p.remainder).length
noncomputable def Parameters.coreRows (p : Parameters) : Nat := p.t + p.c + p.pinCount
noncomputable def Parameters.coreColumns (p : Parameters) : Nat := 2 * p.t + p.pinCount
noncomputable def Parameters.identityRows (p : Parameters) : Nat := p.k - p.coreRows
noncomputable def Parameters.fillerColumns (p : Parameters) : Nat :=
  p.width - p.coreColumns - p.identityRows

theorem parameter_f_eq_order (p : Parameters) : p.f = orderOf (p.q : ZMod 512) := by
  simpa only [Parameters.f, Parameters.primeUnit, ZMod.coe_unitOfCoprime] using
    (orderOf_units (y := p.primeUnit)).symm

theorem parameter_f_pos (p : Parameters) : 0 < p.f := orderOf_pos _

theorem parameter_f_dvd (p : Parameters) : p.f ∣ 256 := by
  rw [← units_mod_512_card]
  exact orderOf_dvd_card

theorem parameter_f_le (p : Parameters) : p.f ≤ 256 :=
  Nat.le_of_dvd (by decide) (parameter_f_dvd p)

theorem parameter_crt_exact (p : Parameters) : p.crtCount * p.f = 256 :=
  Nat.div_mul_cancel (parameter_f_dvd p)

theorem parameter_crt_pos (p : Parameters) : 0 < p.crtCount :=
  Nat.div_pos (parameter_f_le p) (parameter_f_pos p)

theorem parameter_crt_le (p : Parameters) : p.crtCount ≤ 256 := Nat.div_le_self _ _

theorem parameter_threshold_pos (p : Parameters) : 0 < p.threshold := by
  have hs := parameter_crt_pos p
  have hq : 0 < p.q := by have := (parameter_prime_interval p).1; omega
  exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hq)) (Nat.two_pow_pos _)

theorem parameter_q_dyadic (p : Parameters) : p.q < 2 ^ (2 * p.b + 5) := by
  have h := (parameter_prime_interval p).2
  have hid : 32 * p.n ^ 2 = 2 ^ (2 * p.b + 5) := by
    rw [parameter_n_eq_two_pow, ← pow_mul, pow_add]
    rw [Nat.mul_comm p.b 2]
    norm_num
    omega
  rwa [hid] at h

/-- The original displayed coefficient-count estimate, with no assumed width. -/
theorem parameter_width_bound (p : Parameters) : p.width ≤ p.k * (p.b + 90) := by
  apply (sourceWidth_le_iff p.threshold p.f _ (parameter_threshold_pos p)
    (parameter_f_pos p)).mpr
  have hk := parameter_k_min p
  have hf := parameter_f_pos p
  have hb := parameter_b_min p
  have hs := parameter_crt_pos p
  have hsmax := parameter_crt_le p
  have hqpow : p.q ^ (p.k * p.f) < (2 ^ (2 * p.b + 5)) ^ (p.k * p.f) :=
    Nat.pow_lt_pow_left (parameter_q_dyadic p) (by nlinarith)
  have hfac : 8 * p.crtCount ≤ 2 ^ 11 := by norm_num; omega
  have hfirst : 8 * p.crtCount * p.q ^ (p.k * p.f) <
      2 ^ 11 * (2 ^ (2 * p.b + 5)) ^ (p.k * p.f) := by
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hqpow (by omega))
      (Nat.mul_le_mul_right _ hfac)
  have htotal : p.threshold <
      2 ^ (11 + (2 * p.b + 5) * (p.k * p.f) + 2 * p.precision) := by
    have hh := Nat.mul_lt_mul_of_pos_right hfirst (Nat.two_pow_pos (2 * p.precision))
    simpa only [Parameters.threshold, ← pow_mul, ← pow_add] using hh
  have hkf : p.k ≤ p.k * p.f := Nat.le_mul_of_pos_right _ hf
  have hkf1 : 1 ≤ p.k * p.f := by omega
  have hrest : 512 * p.k + 51 ≤ 563 * (p.k * p.f) := by omega
  have hcoeff : 2 * p.b + 568 ≤ 6 * p.b + 540 := by omega
  have hmul := Nat.mul_le_mul_right (p.k * p.f) hcoeff
  have hexp : 11 + (2 * p.b + 5) * (p.k * p.f) + 2 * p.precision ≤
      6 * p.f * (p.k * (p.b + 90)) := by
    rw [Parameters.precision, parameter_dimension_identity]
    nlinarith
  exact lt_of_lt_of_le htotal (Nat.pow_le_pow_right (by decide) hexp)

theorem parameter_coefficient_bound (p : Parameters) :
    p.coefficientCount ≤ p.n * (p.b + 90) := by
  have h := Nat.mul_le_mul_left 256 (parameter_width_bound p)
  simpa only [Parameters.coefficientCount, parameter_dimension_identity, Nat.mul_assoc] using h

/-- The original strict lower-width rule is also derived from the generated modulus. -/
theorem parameter_width_gt_twice_k (p : Parameters) : 2 * p.k < p.width := by
  apply sourceWidth_gt_twice_k
  · have := parameter_k_min p; omega
  · exact parameter_f_pos p
  · exact parameter_crt_pos p
  · have hn := parameter_n_min p
    have hq := (parameter_prime_interval p).1
    norm_num at hn ⊢
    nlinarith

theorem offset_scaled_le_two_pow (b : Nat) (hb : 20 ≤ b) :
    1024 * (b + 90) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    omega

theorem scaled_le_two_pow (b : Nat) (hb : 20 ≤ b) :
    4096 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    omega

theorem pinList_length_le_four_mul (b n B R : Nat) (hb : 20 ≤ b)
    (hn : n = 2 ^ b) (hB : B ^ 2 < 2 * n ^ 2) (hR : R ≤ B ^ 2) :
    (Compiler.pinList R).length ≤ 4 * b := by
  have hp : n ^ 2 = 4 ^ b := by
    rw [hn, ← pow_mul, Nat.mul_comm b 2, pow_mul]
    norm_num
  have hRpow : R < 4 ^ (b + 1) := by
    rw [pow_succ]
    rw [hp] at hB
    omega
  have h := Compiler.pinList_length_le R (b + 1) hRpow
  omega

theorem ceilSqrt_scaled_square_le (x : Nat) (hx : 0 < x) :
    ceilSqrt (1024 * x) ^ 2 ≤ 1089 * x := by
  have harg : 0 < 1024 * x := by omega
  have hspos := ceilSqrt_pos (1024 * x) harg
  have hprev := ceilSqrt_previous_square (1024 * x) harg
  have hs : ceilSqrt (1024 * x) ≤ 32 * x := by
    apply (ceilSqrt_le_iff _ _).mpr
    nlinarith
  have heq : ceilSqrt (1024 * x) - 1 + 1 = ceilSqrt (1024 * x) := by omega
  nlinarith


/-- Both dyadic logarithmic budgets hold for every generated dimension. -/
theorem parameter_log_budgets (p : Parameters) :
    1024 * (p.b + 90) ≤ p.n ∧ 4096 * p.b ≤ p.n := by
  rw [parameter_n_eq_two_pow]
  exact ⟨offset_scaled_le_two_pow p.b (parameter_b_min p),
    scaled_le_two_pow p.b (parameter_b_min p)⟩

theorem parameter_coefficient_pos (p : Parameters) : 0 < p.coefficientCount := by
  have h := parameter_width_gt_twice_k p
  unfold Parameters.coefficientCount
  omega

/-- The sharp ceiling-root estimate used in the source, rather than an
asymptotic radius placeholder. -/
theorem parameter_radius_square_bound (p : Parameters) :
    p.radius ^ 2 ≤ 1089 * p.n * (p.b + 90) := by
  have h := ceilSqrt_scaled_square_le p.coefficientCount (parameter_coefficient_pos p)
  have hc := Nat.mul_le_mul_left 1089 (parameter_coefficient_bound p)
  exact le_trans h (by simpa only [Nat.mul_assoc] using hc)

theorem parameter_radius_square_lt (p : Parameters) : p.radius ^ 2 < 2 * p.n ^ 2 := by
  have hB := parameter_radius_square_bound p
  have hlog := (parameter_log_budgets p).1
  have hmul := Nat.mul_le_mul_left p.n hlog
  have hn := parameter_n_pos p
  nlinarith

/-- Both original no-wrap requirements are generated facts, not caller inputs. -/
theorem parameter_noWrap (p : Parameters) :
    2 * p.radius + 1 < p.q ∧ 4 < p.q := by
  have hB := parameter_radius_square_lt p
  have hn := parameter_n_pos p
  have hq := (parameter_prime_interval p).1
  have hb : p.radius ≤ 2 * p.n := by nlinarith
  constructor <;> nlinarith

/-- The square-root capacity comes directly from nextpow2's input. -/
theorem parameter_graph_sqrt_bound (p : Parameters) :
    1024 * (p.t + p.c) < Nat.sqrt p.n := by
  have h := (parameter_input_bound p).2
  have hs : 1024 * p.T ≤ Nat.sqrt p.n := by
    apply Nat.le_sqrt'.mpr
    norm_num at h
    nlinarith
  unfold Parameters.T at hs
  omega

theorem parameter_graph_scaled_bound (p : Parameters) :
    1024 * (p.t + p.c) < p.n := by
  exact lt_of_lt_of_le (parameter_graph_sqrt_bound p) (Nat.sqrt_le_self _)

theorem parameter_boolean_lt_k (p : Parameters) : p.t < p.k := by
  have h := parameter_graph_scaled_bound p
  rw [parameter_dimension_identity] at h
  omega

/-- There is a strictly positive norm remainder for the exact base-four pins. -/
theorem parameter_boolean_lt_radius_sq (p : Parameters) : p.t < p.radius ^ 2 := by
  have ht := parameter_boolean_lt_k p
  have hw := parameter_width_gt_twice_k p
  have hB := ceilSqrt_square_upper (1024 * p.coefficientCount)
  change 1024 * p.coefficientCount ≤ p.radius ^ 2 at hB
  unfold Parameters.coefficientCount at hB
  omega

theorem parameter_remainder_pos (p : Parameters) : 0 < p.remainder := by
  have h := parameter_boolean_lt_radius_sq p
  unfold Parameters.remainder
  omega

/-- Exactly the recursively emitted original pins fit the logarithmic budget. -/
theorem parameter_pinCount_le (p : Parameters) : p.pinCount ≤ 4 * p.b := by
  apply pinList_length_le_four_mul p.b p.n p.radius p.remainder
    (parameter_b_min p) (parameter_n_eq_two_pow p) (parameter_radius_square_lt p)
  exact Nat.sub_le _ _

theorem parameter_pin_scaled_bound (p : Parameters) : 1024 * p.pinCount ≤ p.n := by
  have hp := parameter_pinCount_le p
  have hb := (parameter_log_budgets p).2
  omega

theorem parameter_coreRows_scaled_bound (p : Parameters) : 512 * p.coreRows < p.n := by
  have ht := parameter_graph_scaled_bound p
  have hp := parameter_pin_scaled_bound p
  unfold Parameters.coreRows
  omega

theorem parameter_coreRows_lt_k (p : Parameters) : p.coreRows < p.k := by
  have h := parameter_coreRows_scaled_bound p
  have hk := parameter_k_min p
  rw [parameter_dimension_identity] at h
  omega

theorem parameter_identityRows_pos (p : Parameters) : 0 < p.identityRows := by
  have h := parameter_coreRows_lt_k p
  unfold Parameters.identityRows
  omega

/-- Both all pair/pin columns and the requested identity filler fit at once. -/
theorem parameter_fillerCapacity (p : Parameters) :
    p.coreColumns + p.identityRows < p.width := by
  have ht := parameter_boolean_lt_k p
  have hw := parameter_width_gt_twice_k p
  have hc := parameter_coreRows_lt_k p
  unfold Parameters.coreColumns Parameters.identityRows Parameters.coreRows at *
  omega

theorem parameter_coreColumns_lt_width (p : Parameters) : p.coreColumns < p.width := by
  have h := parameter_fillerCapacity p
  omega

theorem parameter_fillerColumns_pos (p : Parameters) : 0 < p.fillerColumns := by
  have h := parameter_fillerCapacity p
  unfold Parameters.fillerColumns
  omega

theorem parameter_row_dimension (p : Parameters) : p.coreRows + p.identityRows = p.k := by
  have h := parameter_coreRows_lt_k p
  unfold Parameters.identityRows
  omega

theorem parameter_column_dimension (p : Parameters) :
    p.coreColumns + p.identityRows + p.fillerColumns = p.width := by
  have h := parameter_fillerCapacity p
  unfold Parameters.fillerColumns
  omega

/-- A single generated-data certificate for graph-to-matrix integration. -/
theorem parameter_capacities (p : Parameters) :
    p.t < p.radius ^ 2 ∧ 2 * p.radius + 1 < p.q ∧ 4 < p.q ∧
      p.pinCount ≤ 4 * p.b ∧ p.coreRows < p.k ∧
      p.coreColumns + p.identityRows < p.width ∧
      p.coreRows + p.identityRows = p.k ∧
      p.coreColumns + p.identityRows + p.fillerColumns = p.width := by
  exact ⟨parameter_boolean_lt_radius_sq p, (parameter_noWrap p).1,
    (parameter_noWrap p).2, parameter_pinCount_le p, parameter_coreRows_lt_k p,
    parameter_fillerCapacity p, parameter_row_dimension p, parameter_column_dimension p⟩

/-- The source's integer binary logarithm agrees with the exponent used here. -/
theorem parameter_b_eq_log2 (p : Parameters) : p.b = Nat.log2 p.n := by
  rw [parameter_n_eq_two_pow, Nat.log2_eq_log_two, Nat.log_pow (by decide)]

theorem parameter_nextpow2_minimum (p : Parameters) (e : Nat) :
    p.n ≤ 2 ^ e ↔ p.inputBound ≤ 2 ^ e := nextPowerOfTwo_le_pow_iff _ _

theorem parameter_n_lt_twice_input (p : Parameters) : p.n < 2 * p.inputBound := by
  apply pow_clog_lt_twice
  unfold Parameters.inputBound
  have ht := parameter_T_pos p
  have h : 0 < 2 ^ 20 * p.T ^ 2 := by positivity
  exact lt_of_lt_of_le h (le_max_right _ _)

/-- Modular multiplicative-order minimality, including the usual residue equation. -/
theorem parameter_f_dvd_iff (p : Parameters) (e : Nat) :
    p.f ∣ e ↔ (p.q : ZMod 512) ^ e = 1 := by
  change orderOf p.primeUnit ∣ e ↔ _
  rw [orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have hv := congrArg (fun u : (ZMod 512)ˣ => (u : ZMod 512)) h
    simpa [Parameters.primeUnit] using hv
  · intro h
    apply Units.ext
    simpa [Parameters.primeUnit] using h

theorem parameter_f_minimum (p : Parameters) :
    0 < p.f ∧ (p.q : ZMod 512) ^ p.f = 1 ∧
      ∀ e : Nat, 0 < e → (p.q : ZMod 512) ^ e = 1 → p.f ≤ e := by
  exact ⟨parameter_f_pos p, (parameter_f_dvd_iff p _).mp (dvd_refl _),
    fun e he hpow => Nat.le_of_dvd he ((parameter_f_dvd_iff p e).mpr hpow)⟩

theorem parameter_1024_dvd_n (p : Parameters) : 1024 ∣ p.n := by
  have h : 10 ≤ p.b := by have := parameter_b_min p; omega
  have hd : 2 ^ 10 ∣ 2 ^ p.b := pow_dvd_pow 2 h
  norm_num only [show 2 ^ 10 = 1024 by norm_num] at hd
  simpa only [parameter_n_eq_two_pow] using hd

/-- Integer-division versions imply the source's corresponding real inequalities. -/
theorem parameter_log_division_bounds (p : Parameters) :
    p.b + 90 ≤ p.n / 1024 ∧ 4 * p.b ≤ p.n / 1024 := by
  have h := parameter_log_budgets p
  omega

theorem parameter_graph_sqrt_division_bound (p : Parameters) :
    p.t + p.c < Nat.sqrt p.n / 1024 := by
  have h := (parameter_input_bound p).2
  have hs : 1024 * p.T ≤ Nat.sqrt p.n := by
    apply Nat.le_sqrt'.mpr
    norm_num at h
    nlinarith
  unfold Parameters.T at hs
  omega

theorem parameter_coreRows_lt_half_k (p : Parameters) : p.coreRows < p.n / 512 := by
  have hs := parameter_coreRows_scaled_bound p
  have hd := Nat.mod_eq_zero_of_dvd (parameter_1024_dvd_n p)
  omega

/-- The actual base-four digit-length estimate is retained, not just its relaxed bound. -/
theorem parameter_pin_digit_budget (p : Parameters) :
    p.pinCount ≤ 3 * (Nat.log 4 p.remainder + 1) ∧
      3 * (Nat.log 4 p.remainder + 1) ≤ 4 * p.b := by
  refine ⟨pinList_length_le _ _ (Nat.lt_pow_succ_log_self (by decide) _), ?_⟩
  have hR := parameter_remainder_pos p
  have hB := parameter_radius_square_lt p
  have hp : p.n ^ 2 = 4 ^ p.b := by
    rw [parameter_n_eq_two_pow, ← pow_mul, Nat.mul_comm p.b 2, pow_mul]
    norm_num
  have hRpow : p.remainder < 4 ^ (p.b + 1) := by
    have hr : p.remainder ≤ p.radius ^ 2 := Nat.sub_le _ _
    rw [pow_succ]
    rw [hp] at hB
    omega
  have hlog := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hR) hRpow
  have hb := parameter_b_min p
  omega

/-- The filler expression simplifies without any truncated-subtraction loss. -/
theorem parameter_filler_formula (p : Parameters) :
    p.fillerColumns = p.width - p.k - p.t + p.c := by
  have hcore := parameter_coreRows_lt_k p
  have hfit := parameter_fillerCapacity p
  have hw := parameter_width_gt_twice_k p
  have ht := parameter_boolean_lt_k p
  unfold Parameters.fillerColumns Parameters.coreColumns Parameters.identityRows
    Parameters.coreRows at *
  omega

end NuSeal.Compiler
