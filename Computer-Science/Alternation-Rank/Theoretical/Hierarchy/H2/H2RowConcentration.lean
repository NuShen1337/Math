import Theoretical.Hierarchy.H2.H2RawCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Empirical

open BatchAdvice FiniteConcentration LocalCert

noncomputable section

variable {Ω : Type} [Fintype Ω] {t q : Nat}

/-- Number of covered slots across a row. We sample Ω independently,
without any independence requirement on the slots in one sample. -/
def score (V : Ω × Fin q → Prop) (r : Fin t → Ω) :=
  ∑ i, eventCount (Fin q) fun k => V (r i, k)

def high (V : Ω × Fin q → Prop) (r : Fin t → Ω) :=
  20 * t * eventCount _ V + t * Fintype.card Ω < 20 * score V r * Fintype.card Ω

def low (V : Ω × Fin q → Prop) (r : Fin t → Ω) :=
  20 * score V r * Fintype.card Ω + t * Fintype.card Ω < 20 * t * eventCount _ V

private def fraction (V : Ω × Fin q → Prop) (u : Ω) : ℝ :=
  (eventCount (Fin q) (fun k => V (u, k)) : ℝ) / q

private theorem mean (V : Ω × Fin q → Prop) :
    uniformMean (fraction V) = (eventCount _ V : ℝ) / q / Fintype.card Ω := by
  rw [eventCount_pair V]
  simp only [uniformMean, fraction, uniformPrior, ← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum]
  ring

omit [Fintype Ω] in
private theorem total (V : Ω × Fin q → Prop) (r : Fin t → Ω) :
    (∑ i, fraction V (r i)) = (score V r : ℝ) / q := by
  simp only [score, fraction, Nat.cast_sum, Finset.sum_div]

private theorem decay (n q : Nat) (hq : 0 < q) :
    Real.exp (-((1 / (20 * (q : ℝ))) ^ 2 * adviceTapeCount n q / 4)) ≤
      1 / 2 ^ (n + 2) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have e : (1 / (20 * (q : ℝ))) ^ 2 * adviceTapeCount n q / 4 = (↑(n + 1) : ℝ) * 3 := by
    unfold adviceTapeCount
    push_cast
    field_simp
    ring
  rw [e, Real.exp_neg, Real.exp_nat_mul, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h3 : (2 : ℝ) ^ 2 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h3 (n + 1))
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem scale_tail {T : Type} [Fintype T] [Nonempty T] {P Q : T → Prop} {n : Nat}
    (sub : ∀ r, P r → Q r)
    (prob : (eventCount T Q : ℝ) / Fintype.card T ≤ 1 / 2 ^ (n + 2)) :
    2 ^ (n + 2) * eventCount T P ≤ Fintype.card T := by
  refine (Nat.mul_le_mul_left _ (eventCount_mono sub)).trans ?_
  have pos : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have e := (div_le_div_iff₀ pos (show 0 < (2 : ℝ) ^ (n + 2) by positivity)).mp prob
  rw [one_mul, mul_comm] at e
  exact_mod_cast e

variable [Nonempty Ω]

/-- Both deviations by more than one twentieth of a slot per sample
are exponentially unlikely at the original repetition count. -/
theorem tails (n : Nat) (hq : 0 < q) (V : Ω × Fin q → Prop) :
    let T := Fin (adviceTapeCount n q) → Ω
    2 ^ (n + 2) * eventCount T (high V) ≤ Fintype.card T ∧
    2 ^ (n + 2) * eventCount T (low V) ≤ Fintype.card T := by
  let t := adviceTapeCount n q
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by positivity
  have hN : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  let ε : ℝ := 1 / (20 * (q : ℝ))
  have hε : ε ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : ∀ u, 0 ≤ fraction V u := fun _ => by unfold fraction; positivity
  have h1 (u) : fraction V u ≤ 1 := by
    rw [fraction, div_le_iff₀ hq₀, one_mul]
    exact_mod_cast (eventCount_le_card _).trans_eq (Fintype.card_fin q)
  have upper := uniform_mean_upper_tail _ h0 h1 t ε (by unfold ε; positivity) hε
  have lower := uniform_mean_lower_tail _ h0 h1 t ε (by unfold ε; positivity) hε
  constructor
  · refine scale_tail ?_ (upper.trans (decay n q hq))
    intro r bad
    rw [Finset.sum_sub_distrib, total, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mean]
    have b : (20 : ℝ) * t * eventCount _ V + t * (Fintype.card Ω : ℝ) <
        20 * (score V r : ℝ) * Fintype.card Ω := by exact_mod_cast bad
    unfold ε
    field_simp
    linarith
  · refine scale_tail ?_ (lower.trans (decay n q hq))
    intro r bad
    rw [Finset.sum_sub_distrib, total, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mean]
    have b : (20 : ℝ) * score V r * Fintype.card Ω + t * (Fintype.card Ω : ℝ) <
        20 * (t : ℝ) * eventCount _ V := by exact_mod_cast bad
    unfold ε
    field_simp
    linarith

/-- The integer threshold allows a deficit of one tenth per sample,
including the rounding loss in the calibrated threshold. -/
def near (V : Ω × Fin q → Prop) (t w : Nat) :=
  20 * t * eventCount _ V ≤ 20 * w * Fintype.card Ω + 2 * t * Fintype.card Ω

omit [Nonempty Ω] in
theorem near_of_not_low (V : Ω × Fin q → Prop) (r : Fin t → Ω) (h : ¬ low V r) :
    near V t (score V r) := by
  unfold low at h
  unfold near
  rw [mul_assoc 2]
  omega

private theorem gap {T Y K R N w s g : Nat} (pos : 0 < N)
    (split : Y = K + R) (large : N < 4 * R)
    (hit : 20 * T * Y ≤ 20 * w * N + 2 * T * N)
    (small : 20 * s * N ≤ 20 * T * K + T * N) (sub : w ≤ s + g) :
    T ≤ 10 * g := by
  have gap := Nat.mul_le_mul_left (5 * T) (le_of_lt large)
  have cover := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 20 sub)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [split] at hit
  nlinarith

theorem fresh (V K R : Ω × Fin q → Prop)
    (split : eventCount _ V = eventCount _ K + eventCount _ R)
    (large : Fintype.card Ω < 4 * eventCount _ R)
    {r : Fin t → Ω} {w g : Nat} (hit : near V t w) (small : ¬ high K r)
    (sub : w ≤ score K r + g) : t ≤ 10 * g :=
  gap Fintype.card_pos split large hit (not_lt.mp small) sub

theorem aggregate {T : Type} [Fintype T] (win bad : T → Prop) (gain : T → Nat)
    {p t : Nat}
    (freq : Fintype.card T ≤ p * eventCount _ win)
    (rare : 2 * p * eventCount _ bad ≤ Fintype.card T)
    (drop : ∀ r, win r → ¬ bad r → t ≤ 10 * gain r) :
    t * Fintype.card T ≤ 20 * p * ∑ r, gain r := by
  classical
  have h : t * eventCount _ win ≤ t * eventCount _ bad + 10 * ∑ r, gain r := by
    simp only [eventCount, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases h₁ : win r
    · by_cases h₂ : bad r
      · simp [h₁, h₂]
      · simpa [h₁, h₂] using drop r h₁ h₂
    · simp [h₁]
  have a := Nat.mul_le_mul_left (2 * t) freq
  have b := Nat.mul_le_mul_left t rare
  have c := Nat.mul_le_mul_left (2 * p) h
  nlinarith

variable {K : Type}

/-- At position i the key can depend arbitrarily on every other sample.
The generator itself can still read the entire sample at i. -/
def OffDiagonal (key : (Fin t → Ω) → Fin t → K) :=
  ∀ r i u, key (Function.update r i u) i = key r i

def gains (F : K → Ω × Fin q → Prop) (key : (Fin t → Ω) → Fin t → K)
    (r : Fin t → Ω) :=
  ∑ i, eventCount (Fin q) fun k => F (key r i) (r i, k)

private def swap (i : Fin t) : (Ω × (Fin t → Ω)) ≃ (Ω × (Fin t → Ω)) :=
  let f := fun p : Ω × (Fin t → Ω) => (p.2 i, Function.update p.2 i p.1)
  have invol : Function.Involutive f := by
    rintro ⟨u, r⟩
    simp [f]
  ⟨f, f, invol, invol⟩

omit [Nonempty Ω] in
private theorem coordinate (F : K → Ω × Fin q → Prop) {key : (Fin t → Ω) → Fin t → K}
    (ind : OffDiagonal key) (i : Fin t) :
    Fintype.card Ω * (∑ r, eventCount (Fin q) (fun k => F (key r i) (r i, k))) =
      ∑ r, eventCount _ (F (key r i)) := by
  let f := fun p : Ω × (Fin t → Ω) => eventCount (Fin q) (fun k => F (key p.2 i) (p.1, k))
  have e := Equiv.sum_comp (swap i) f
  simp only [Fintype.sum_prod_type, swap, Equiv.coe_fn_mk, f, ind _ _ _] at e
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_comm (s := Finset.univ (α := Ω))
    (t := Finset.univ (α := Fin t → Ω))] at e
  simpa only [eventCount_pair] using e

/-- Exchange a fresh sample with coordinate i before fixing the key.
No program or independence assumption is required for the rest of the row. -/
theorem extract (ht : 0 < t) (F : K → Ω × Fin q → Prop)
    {key : (Fin t → Ω) → Fin t → K} (ind : OffDiagonal key) (c : Nat)
    (ok : t * Fintype.card (Fin t → Ω) ≤ c * ∑ r, gains F key r) :
    ∃ a, Fintype.card Ω ≤ c * eventCount _ (F a) := by
  by_contra! fail
  have eq : Fintype.card Ω * (∑ r, gains F key r) =
      ∑ i, ∑ r, eventCount _ (F (key r i)) := by
    unfold gains
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => coordinate F ind i
  have lower := Nat.mul_le_mul_left (Fintype.card Ω) ok
  rw [mul_left_comm _ c, eq] at lower
  have strict : c * (∑ i, ∑ r, eventCount _ (F (key r i))) <
      Fintype.card Ω * (t * Fintype.card (Fin t → Ω)) := by
    let _ : NeZero t := ⟨ht.ne'⟩
    rw [Finset.mul_sum]
    calc
      _ < ∑ _ : Fin t, ∑ _ : Fin t → Ω, Fintype.card Ω := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => fail (key r i)
      _ = _ := by simp; ring
  exact (not_lt.mpr lower) strict

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Empirical
