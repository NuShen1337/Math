import Theoretical.LocalCert.LocalCertOccupancyModel
import Theoretical.LocalCert.LocalCertCoupling
import Theoretical.LocalCert.LocalCertBHZ
import Theoretical.LocalCert.Occupancy
import Theoretical.LocalCert.OccupancyRenyi

open scoped BigOperators

namespace NPOracle.LocalCert

open Occupancy TodaExistential.Timed

section OccupancyBounds

/-- Pushforward of a non-negative measure is non-negative. -/
theorem pushforward_nonneg {Q Ctx : Type} [Fintype Q] [DecidableEq Ctx]
    (τ : Q → Ctx) {ν : Q → ℝ} (hν : ∀ z, 0 ≤ ν z) (t : Ctx) :
    0 ≤ pushforward τ ν t :=
  Finset.sum_nonneg fun z _ => by split <;> [exact hν z; exact le_rfl]

/-- Pushforward preserves total mass and event probabilities. -/
theorem pushforward_eventMass {Q Ctx : Type} [Fintype Q] [Fintype Ctx] [DecidableEq Ctx]
    (τ : Q → Ctx) (ν : Q → ℝ) (E : Ctx → Prop) :
    eventMass (pushforward τ ν) E = eventMass ν (fun z => E (τ z)) := by
  classical
  unfold eventMass mean pushforward Occupancy.indicator
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (τ z)]
  · simp
  · intro t _ ht; simp [Ne.symm ht]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem pushforward_sum_one {Q Ctx : Type} [Fintype Q] [Fintype Ctx] [DecidableEq Ctx]
    (τ : Q → Ctx) {ν : Q → ℝ} (hν : (∑ z, ν z) = 1) :
    (∑ t, pushforward τ ν t) = 1 := by
  have h := pushforward_eventMass τ ν (fun _ => True)
  simpa [eventMass, mean, Occupancy.indicator, hν] using h

theorem avgOccupancy_nonneg {Ω Q Outcome : Type} [Fintype Ω] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (T : Ω → AdaptiveTree Q Outcome q) (z : Q) :
    0 ≤ avgOccupancy p T z := by
  unfold avgOccupancy avgStepMarginal
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    div_nonneg (Finset.sum_nonneg fun ω _ => stepMarginal_nonneg hp (T ω) i z) (Nat.cast_nonneg _))

theorem avgOccupancy_sum_one {Ω Q Outcome : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype Q] [DecidableEq Q] (p : Q → ℝ) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) :
    (∑ z : Q, avgOccupancy p T z) = 1 := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Ω)).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold avgOccupancy avgStepMarginal
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hi (i : Fin q) : ∑ z : Q, (∑ ω : Ω, stepMarginal p (T ω) i z) / (Fintype.card Ω : ℝ) = 1 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [stepMarginal_sum_one]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

theorem treeHitProb_le_one {Ω Q Outcome : Type} [Fintype Ω] {p : Q → ℝ} (hp : ValidProb p)
    {q : Nat} (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop) :
    treeHitProb p T bad ≤ 1 := by
  classical
  by_cases hΩ : Fintype.card Ω = 0
  · simp [treeHitProb, avgExecExpect, hΩ]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Nat.pos_of_ne_zero hΩ
  unfold treeHitProb avgExecExpect
  rw [div_le_one hc]
  refine (Finset.sum_le_sum fun ω _ =>
    (execExpect_mono hp (T ω) fun _ => by split <;> norm_num).trans_eq (execExpect_const _ _ 1)).trans_eq ?_
  simp

/-- **§B.5 Occupancy hit bound**: `h_x ≤ q * ν̄_x(B)`. -/
theorem occupancy_hit_bound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop) :
    treeHitProb p T bad ≤ (q : ℝ) * eventMass (avgOccupancy p T) bad := by
  classical
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hper (ω : Ω) (inst : ∀ ty : QueryTranscript Q Outcome q, Decidable (∃ i : Fin q, bad (ty.1 i).1)) :
      execExpect p (T ω) (fun ty => @ite ℝ (∃ i : Fin q, bad (ty.1 i).1) (inst ty) 1 0) ≤
        ∑ i : Fin q, stepQueryExpect p (T ω) i (Occupancy.indicator bad) := by
    unfold stepQueryExpect
    rw [← execExpect_sum]
    refine execExpect_mono hp (T ω) fun ty => ?_
    cases inst ty with
    | isTrue h =>
      obtain ⟨i, hi⟩ := h
      refine (show (1 : ℝ) = Occupancy.indicator bad (ty.1 i).1 by simp [Occupancy.indicator, hi]).trans_le ?_
      exact Finset.single_le_sum (f := fun j : Fin q => Occupancy.indicator bad (ty.1 j).1)
        (fun _ _ => by unfold Occupancy.indicator; split <;> norm_num) (Finset.mem_univ i)
    | isFalse _ =>
      exact Finset.sum_nonneg fun _ _ => by unfold Occupancy.indicator; split <;> norm_num
  have hdiv : treeHitProb p T bad ≤
      (∑ ω : Ω, ∑ i : Fin q, ∑ z : Q, stepMarginal p (T ω) i z * Occupancy.indicator bad z) /
        (Fintype.card Ω : ℝ) := by
    unfold treeHitProb avgExecExpect
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ?_) (Nat.cast_nonneg _)
    dsimp only
    exact (hper ω _).trans_eq (Finset.sum_congr rfl fun i _ => stepQueryExpect_eq_sum p (T ω) i _)
  refine hdiv.trans_eq ?_
  unfold eventMass mean avgOccupancy avgStepMarginal
  have h1 : (∑ ω : Ω, ∑ i : Fin q, ∑ z : Q, stepMarginal p (T ω) i z * Occupancy.indicator bad z) /
      (Fintype.card Ω : ℝ) =
      ∑ ω : Ω, ∑ i : Fin q, ∑ z : Q, stepMarginal p (T ω) i z * Occupancy.indicator bad z / (Fintype.card Ω : ℝ) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_div ..
  have h2 : (q : ℝ) * ∑ z : Q,
      ((1 / (q : ℝ)) * ∑ i : Fin q, (∑ ω : Ω, stepMarginal p (T ω) i z) / (Fintype.card Ω : ℝ)) *
        Occupancy.indicator bad z =
      ∑ z : Q, ∑ i : Fin q, ∑ ω : Ω, stepMarginal p (T ω) i z * Occupancy.indicator bad z / (Fintype.card Ω : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hq', one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => div_mul_eq_mul_div _ _ _
  rw [h1, h2, Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Context-projected occupancy hit bound (§B.5): `h_x ≤ q * (τ_* ν̄_x)(B_ctx)`. -/
theorem context_occupancy_hit_bound {Ω Q Ctx Outcome : Type} [Fintype Ω] [Fintype Q]
    [Fintype Ctx] [DecidableEq Q] [DecidableEq Ctx]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (τ : Q → Ctx) (badCtx : Ctx → Prop) :
    treeHitProb p T (fun z => badCtx (τ z)) ≤
      (q : ℝ) * eventMass (pushforward τ (avgOccupancy p T)) badCtx := by
  rw [pushforward_eventMass]
  exact occupancy_hit_bound hp hq T (fun z => badCtx (τ z))

/-- Variable-query counting-measure hit bound (§B.5): `h ≤ Λ(B) = ∑ z, Λ(z) * 1_B(z)`. -/
theorem variable_query_hit_bound {Q Outcome : Type} [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) (d : OracleDecision Q Outcome) (bad : Q → Prop) :
    decisionHitProb p bad d ≤ ∑ z : Q, countingMeasure p d z * Occupancy.indicator bad z := by
  rw [← countingExpect_eq_sum]
  exact decisionHitProb_le_counting hp bad d

/-- **§B.6.1 Tight second-order hit bound**:
`h ≤ min 1 (q * (β + √((K - 1) * (β * (1 - β)))))`. -/
theorem second_order_hit_bound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (bad : Q → Prop)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1)
    (hdens1 : mean prior density = 1)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    let β := eventMass prior bad
    let K := secondMoment prior density
    treeHitProb p T bad ≤ min 1 ((q : ℝ) * (β + Real.sqrt ((K - 1) * (β * (1 - β))))) := by
  refine le_min (treeHitProb_le_one hp T bad) ?_
  refine (occupancy_hit_bound hp hq T bad).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
  have heq : eventMass (avgOccupancy p T) bad = mean prior (fun z => density z * Occupancy.indicator bad z) := by
    unfold eventMass mean
    exact Finset.sum_congr rfl fun z _ => by rw [hrad z, mul_assoc]
  rw [heq]
  exact bounded_density_transport prior density (Occupancy.indicator bad) hprior0 hprior1 hdens1
    (fun z => by unfold Occupancy.indicator; split <;> norm_num)

/-- **§B.6.1 Sharpness**: two-level density achieves exact second moment
`K = v^2 / β + (1 - v)^2 / (1 - β) = 1 + (v - β)^2 / (β * (1 - β))`. -/
theorem second_order_sharp_density {Q : Type} [Fintype Q] (prior : Q → ℝ)
    (htotal : (∑ z, prior z) = 1) (bad : Q → Prop) (β v : ℝ)
    (hβ : eventMass prior bad = β) (hlo : 0 < β) (hhi : β < 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∃ density : Q → ℝ, (∀ z, 0 ≤ density z) ∧ mean prior density = 1 ∧
      mean prior (fun z => density z * Occupancy.indicator bad z) = v ∧
      secondMoment prior density = v ^ 2 / β + (1 - v) ^ 2 / (1 - β) ∧
      secondMoment prior density = 1 + (v - β) ^ 2 / (β * (1 - β)) := by
  obtain ⟨density, hd0, hd1, hdv, hdK⟩ := sharp_event_density prior htotal bad β v hβ hlo hhi hv
  refine ⟨density, hd0, hd1, hdv, ?_, hdK⟩
  rw [hdK]
  have hn : 1 - β ≠ 0 := by linarith
  field_simp [hlo.ne', hn]
  ring

/-- **§B.6.1 Convexity of second moment**:
`K(ν̄ ‖ μ) ≤ (1 / q) * ∑ i, K(ν_i ‖ μ)`. -/
theorem second_moment_convex {Q : Type} [Fintype Q] {q : Nat} (hq : 0 < q)
    (prior : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (density : Fin q → Q → ℝ) :
    secondMoment prior (fun z => (1 / (q : ℝ)) * ∑ i : Fin q, density i z) ≤
      (1 / (q : ℝ)) * ∑ i : Fin q, secondMoment prior (density i) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcs (z : Q) : ((1 / (q : ℝ)) * ∑ i : Fin q, density i z) ^ 2 ≤
      (1 / (q : ℝ)) * ∑ i : Fin q, (density i z) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q)) (fun _ => (1 : ℝ)) (fun i => density i z)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [mul_pow, one_div_pow, show ((∑ i, density i z) ^ 2) = (∑ i, density i z) ^ 2 from rfl]
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hqpos) hqpos]
    nlinarith
  unfold secondMoment mean
  calc
    ∑ z : Q, prior z * ((1 / (q : ℝ)) * ∑ i : Fin q, density i z) ^ 2
        ≤ ∑ z : Q, prior z * ((1 / (q : ℝ)) * ∑ i : Fin q, (density i z) ^ 2) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcs z) (hprior0 z)
    _ = (1 / (q : ℝ)) * ∑ i : Fin q, ∑ z : Q, prior z * (density i z) ^ 2 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring

/-- **§B.6.2 Rényi hit bound**:
for `α > 1`, `h ≤ q * K_α^{1/α} * β^{(α - 1)/α}`. -/
theorem renyi_hit_bound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    {α : ℝ} (hα : 1 < α) {p : Q → ℝ} (hp : ValidProb p) {q : Nat} (hq : 0 < q)
    (T : Ω → AdaptiveTree Q Outcome q) (s : Finset Q)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    treeHitProb p T (fun z => z ∈ s) ≤
      (q : ℝ) * (renyiMoment α prior density ^ (1 / α) * eventPrior s prior ^ ((α - 1) / α)) := by
  refine (occupancy_hit_bound hp hq T (fun z => z ∈ s)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
  have heq : eventMass (avgOccupancy p T) (fun z => z ∈ s) = eventMean s prior density := by
    classical
    unfold eventMass mean eventMean Occupancy.indicator
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun z _ hz => by simp [hz])]
    exact Finset.sum_congr rfl fun z hz => by simp [hz, hrad z]
  rw [heq]
  exact renyi_event_bound hα s hprior0 hdens0

/-- **§B.6.2 Rényi binary data-processing inequality** connected to occupancy. -/
theorem renyi_occupancy_binary_divergence {Q : Type} [Fintype Q] {α : ℝ} (hα : 1 < α)
    (s : Finset Q) {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hprior1 : (∑ z, prior z) = 1) (hdens1 : mean prior density = 1) :
    Real.log (bernoulliMoment α (eventPrior s prior) (eventMean s prior density)) / (α - 1) ≤
      renyiDivergence α prior density :=
  renyi_binary_divergence hα s hprior0 hdens0 (by simpa [mean] using hprior1) hdens1

end OccupancyBounds

section ConcentrationLowerBounds

/-- **§B.6.3 Second-order escape lower bound**:
if `c / q ≤ v` and `0 < β < 1`, then `K ≥ 1 + (max 0 (c / q - β))^2 / (β * (1 - β))`. -/
theorem second_order_escape_lb {Q : Type} [Fintype Q] {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1) (hdens1 : mean prior density = 1)
    (bad : Q → Prop) {c : ℝ} {q : Nat} (hq : 0 < q)
    (hlo : 0 < eventMass prior bad) (hhi : eventMass prior bad < 1)
    (hv : c / (q : ℝ) ≤ mean prior (fun z => density z * Occupancy.indicator bad z)) :
    let β := eventMass prior bad
    1 + (max 0 (c / (q : ℝ) - β)) ^ 2 / (β * (1 - β)) ≤ secondMoment prior density := by
  have _hq := hq
  dsimp only
  set β := eventMass prior bad
  set K := secondMoment prior density
  have htr := bounded_density_transport prior density (Occupancy.indicator bad)
    hprior0 hprior1 hdens1 (fun z => by unfold Occupancy.indicator; split <;> norm_num)
  dsimp only at htr
  have hden : 0 < β * (1 - β) := mul_pos hlo (by linarith)
  have hKge1 : 1 ≤ K := by
    have hnn : 0 ≤ mean prior (fun z => (density z - 1) ^ 2) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hprior0 z) (sq_nonneg _)
    have hexp : mean prior (fun z => (density z - 1) ^ 2) = K - 1 := by
      unfold mean at hdens1 ⊢
      unfold K secondMoment mean
      have hp (z : Q) : prior z * (density z - 1) ^ 2 =
          prior z * density z ^ 2 - (prior z * density z) * 2 + prior z := by ring
      simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hdens1, hprior1]
      ring
    linarith
  by_cases hgap : β < c / (q : ℝ)
  · have hmax : max 0 (c / (q : ℝ) - β) = c / (q : ℝ) - β := max_eq_right (by linarith)
    rw [hmax]
    have htr' : mean prior (fun x => density x * Occupancy.indicator bad x) ≤
        β + Real.sqrt ((K - 1) * (β * (1 - β))) := htr
    have hdiff : c / (q : ℝ) - β ≤ Real.sqrt ((K - 1) * (β * (1 - β))) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hdiff 2
    rw [Real.sq_sqrt (mul_nonneg (by linarith) hden.le)] at hsq
    have hdiv : (c / (q : ℝ) - β) ^ 2 / (β * (1 - β)) ≤ K - 1 := (div_le_iff₀ hden).mpr hsq
    linarith
  · have hmax : max 0 (c / (q : ℝ) - β) = 0 := max_eq_left (by linarith)
    rw [hmax]; norm_num; exact hKge1

/-- **§B.6.3 Rényi divergence escape lower bound**:
for `α > 1`, `c > 0`, `q ≥ 1`, `0 < β`, if `c / q ≤ v`, then
`D_α ≥ log (1 / β) - (α / (α - 1)) * log (q / c)`. -/
theorem renyi_escape_lb {Q : Type} [Fintype Q] {α c : ℝ} {q : Nat}
    (hα : 1 < α) (hc : 0 < c) (hq : 0 < q) (s : Finset Q) {prior density : Q → ℝ}
    (hprior0 : ∀ z, 0 ≤ prior z) (hdens0 : ∀ z, 0 ≤ density z)
    (hβ : 0 < eventPrior s prior)
    (hv : c / (q : ℝ) ≤ eventMean s prior density) :
    Real.log (1 / eventPrior s prior) - (α / (α - 1)) * Real.log ((q : ℝ) / c) ≤
      renyiDivergence α prior density := by
  set β := eventPrior s prior
  set Kα := renyiMoment α prior density
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcq : 0 < c / (q : ℝ) := div_pos hc hqpos
  have hrb := hv.trans (renyi_event_bound hα s hprior0 hdens0)
  have hKpos : 0 < Kα := by
    by_contra hle
    have hK0 : Kα = 0 := le_antisymm (not_lt.mp hle)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hprior0 z) (Real.rpow_nonneg (hdens0 z) _))
    have hrb' : c / (q : ℝ) ≤ Kα ^ (1 / α) * β ^ ((α - 1) / α) := hrb
    rw [hK0, Real.zero_rpow (by positivity : (1 / α) ≠ 0), zero_mul] at hrb'
    linarith
  have hpow := Real.rpow_le_rpow hcq.le hrb hα0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hKpos.le _) (Real.rpow_nonneg hβ.le _),
      ← Real.rpow_mul hKpos.le, one_div_mul_cancel hα0.ne', Real.rpow_one,
      ← Real.rpow_mul hβ.le, div_mul_cancel₀ _ hα0.ne'] at hpow
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hcq _) hpow
  rw [Real.log_rpow hcq, Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hβ _).ne',
      Real.log_rpow hβ] at hlog
  unfold renyiDivergence
  change Real.log (1 / β) - (α / (α - 1)) * Real.log ((q : ℝ) / c) ≤ Real.log Kα / (α - 1)
  rw [le_div_iff₀ hα1, sub_mul, mul_right_comm, div_mul_cancel₀ _ hα1.ne',
      Real.log_div one_ne_zero hβ.ne', Real.log_one, zero_sub, Real.log_div hqpos.ne' hc.ne']
  rw [Real.log_div hc.ne' hqpos.ne'] at hlog
  linarith

/-- Contrapositive of Corollary 1 + BHZ (§B.6.3):
if `L` is `NP`-hard, `Σ₂^p ≠ Π₂^p`, and `S : LocalCertSystem L`, then for infinitely many
input lengths there exists `x` with `S.badProb x > 1 / 12`. -/
theorem localCert_contrapositive_hit {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L) (hSep : InSigmaTwo ≠ InPiTwo) :
    ∀ cut : Nat, ∃ x : List Bool, cut ≤ x.length ∧ (1 / 12 : ℝ) < S.badProb x := by
  by_contra h
  push Not at h
  exact hSep (localCert_np_hard_collapse S hHard h).2.2

/-- **§B.6.3 End-to-end infinitely-many-lengths concentration lower bound** for any
`LocalCertSystem` of an `NP`-hard language under `Σ₂^p ≠ Π₂^p`:
whenever a reference prior `μ_n` on `BoundedWord (maxQ n)` (with `0 < μ_n(Bad) < 1`)
dominates the normalized query occupancy `ν̄_x` (i.e. `ν̄_x(z) = μ_n(z) * f_x(z)` with
`E_{μ_n}[f_x] = 1` and `h_x ≤ q * ν̄_x(Bad)`), infinitely many lengths `n` admit an input `x`
with `K_x` and `D_α` bounded below by the §B.6.3 formulas (for every `α > 1`). -/
theorem localCert_escape_concentration {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L) (hSep : InSigmaTwo ≠ InPiTwo)
    (Q : Nat → Type) [∀ n, Fintype (Q n)]
    (prior : ∀ n, Q n → ℝ) (bad : ∀ n, Finset (Q n))
    (density : ∀ x : List Bool, Q x.length → ℝ)
    (hprior0 : ∀ n z, 0 ≤ prior n z)
    (hprior1 : ∀ n, (∑ z, prior n z) = 1)
    (hβlo : ∀ n, 0 < eventPrior (bad n) (prior n))
    (hβhi : ∀ n, eventPrior (bad n) (prior n) < 1)
    (hdens0 : ∀ x z, 0 ≤ density x z)
    (hdens1 : ∀ x, mean (prior x.length) (density x) = 1)
    (hhit : ∀ x, S.badProb x ≤ (↑(S.queries.eval x.length) : ℝ) *
      eventMean (bad x.length) (prior x.length) (density x)) :
    ∀ cut : Nat, ∃ x : List Bool, cut ≤ x.length ∧
      let q := S.queries.eval x.length
      let β := eventPrior (bad x.length) (prior x.length)
      1 + (max 0 ((1 / 12 : ℝ) / (q : ℝ) - β)) ^ 2 / (β * (1 - β)) ≤
        secondMoment (prior x.length) (density x) ∧
      ∀ α : ℝ, 1 < α →
        Real.log (1 / β) - (α / (α - 1)) * Real.log (12 * (q : ℝ)) ≤
          renyiDivergence α (prior x.length) (density x) := by
  intro cut
  obtain ⟨x, hlen, hbad⟩ := localCert_contrapositive_hit S hHard hSep cut
  refine ⟨x, hlen, ?_⟩
  let q := S.queries.eval x.length
  have hq : 0 < q := S.queries_pos x.length
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hv : (1 / 12 : ℝ) / (q : ℝ) ≤ eventMean (bad x.length) (prior x.length) (density x) := by
    rw [div_le_iff₀ hqpos]
    have hh : S.badProb x ≤ (q : ℝ) * eventMean (bad x.length) (prior x.length) (density x) := hhit x
    linarith
  have hβ_eq : eventMass (prior x.length) (fun z => z ∈ bad x.length) = eventPrior (bad x.length) (prior x.length) := by
    classical
    unfold eventMass mean eventPrior Occupancy.indicator
    rw [← Finset.sum_subset (Finset.subset_univ (bad x.length)) (fun z _ hz => by simp [hz])]
    exact Finset.sum_congr rfl fun z hz => by simp [hz]
  have hm_eq : mean (prior x.length) (fun z => density x z * Occupancy.indicator (fun w => w ∈ bad x.length) z) =
      eventMean (bad x.length) (prior x.length) (density x) := by
    classical
    unfold mean eventMean Occupancy.indicator
    rw [← Finset.sum_subset (Finset.subset_univ (bad x.length)) (fun z _ hz => by simp [hz])]
    exact Finset.sum_congr rfl fun z hz => by simp [hz]
  constructor
  · have h2 := second_order_escape_lb (hprior0 x.length) (hprior1 x.length) (hdens1 x)
      (fun z => z ∈ bad x.length) hq (hβ_eq ▸ hβlo x.length) (hβ_eq ▸ hβhi x.length) (hm_eq ▸ hv)
    simpa [hβ_eq] using h2
  · intro α hα
    have hr := renyi_escape_lb hα (by norm_num : (0 : ℝ) < 1 / 12) hq (bad x.length)
      (hprior0 x.length) (hdens0 x) (hβlo x.length) hv
    rwa [show (q : ℝ) / (1 / 12 : ℝ) = 12 * (q : ℝ) by ring] at hr

end ConcentrationLowerBounds

section SoftErrorTransfer

/-- **§B.7 Soft pointwise error transfer**:
combining maximal coupling across adaptive transcripts with `Occupancy.centered_density_transport`
and `Occupancy.bounded_density_transport`, if `e(z) = |p(z) - p'(z)|` and `β = E_μ[e]`, then
`TV(T^p, T^{p'}) ≤ q * (β + √((K - 1) * Var_μ(e))) ≤ q * (β + √((K - 1) * β * (1 - β)))`. -/
theorem soft_error_tv_bound {Ω Q Outcome : Type} [Fintype Ω] [Fintype Q] [Fintype Outcome]
    [DecidableEq Q] [DecidableEq Outcome]
    {p p' : Q → ℝ} (hp : ValidProb p) (hp' : ValidProb p')
    {q : Nat} (hq : 0 < q) (T : Ω → AdaptiveTree Q Outcome q)
    (prior density : Q → ℝ) (hprior0 : ∀ z, 0 ≤ prior z) (hprior1 : (∑ z, prior z) = 1)
    (hdens1 : mean prior density = 1)
    (hrad : ∀ z, avgOccupancy p T z = prior z * density z) :
    let e (z : Q) := |p z - p' z|
    let β := mean prior e
    let K := secondMoment prior density
    tv (avgTranscriptProb p T) (avgTranscriptProb p' T) ≤
      (q : ℝ) * (β + Real.sqrt ((K - 1) * variance prior e)) ∧
    (q : ℝ) * (β + Real.sqrt ((K - 1) * variance prior e)) ≤
      (q : ℝ) * (β + Real.sqrt ((K - 1) * (β * (1 - β)))) := by
  dsimp only
  let e (z : Q) := |p z - p' z|
  have he01 (z : Q) : 0 ≤ e z ∧ e z ≤ 1 := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hp z).1, (hp' z).2], by linarith [(hp z).2, (hp' z).1]⟩⟩
  have heq : ∑ z : Q, avgOccupancy p T z * e z = mean prior (fun z => density z * e z) := by
    unfold mean
    exact Finset.sum_congr rfl fun z _ => by rw [hrad z, mul_assoc]
  have hK1 : 0 ≤ secondMoment prior density - 1 := by
    have hnn : 0 ≤ mean prior (fun z => (density z - 1) ^ 2) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hprior0 z) (sq_nonneg _)
    have hexp : mean prior (fun z => (density z - 1) ^ 2) = secondMoment prior density - 1 := by
      unfold mean at hdens1 ⊢
      unfold secondMoment mean
      have hpz (z : Q) : prior z * (density z - 1) ^ 2 =
          prior z * density z ^ 2 - (prior z * density z) * 2 + prior z := by ring
      simp only [hpz, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hdens1, hprior1]
      ring
    linarith
  constructor
  · refine (avg_tv_transcript_le hp hp' hq T).trans ?_
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (centered_density_transport prior density e hprior0 hprior1 hdens1) (Nat.cast_nonneg q)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (bounded_variance prior e hprior0 hprior1 he01) hK1)))
      (Nat.cast_nonneg q)

end SoftErrorTransfer

end NPOracle.LocalCert
