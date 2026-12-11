import Theoretical.Transfer.Negligible
import MathlibImports

/-!
Actual-role sparse coverage from original theory §10.4, separate from the
unrestricted-index map in §10.3. All roots below are integer dyadic brackets.
The good-index set is arbitrary and is never tested by the menu algorithm.
This module proves coverage and resource arithmetic, and records the exact
conditional security implication. The NP-to-original-source algorithm and
its menu distinguisher gap remain separate, explicit obligations.
-/
namespace NuSeal

/-- The legal outer indices used for actual-role coverage. -/
def ActualRoleLegalIndex (N : ℕ) : Prop := 16 ≤ N ∧ ∃ e, N = 2 ^ e

/-- The original §10.4 menu exponent. -/
def actualRoleMenuExponent (d D : ℕ) : ℕ := 2 * d * D + 2

/-- A finite, computable list of every dyadic source size in the required band. -/
def actualRoleSourceMenu (C d D lam : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.log 2 (lam ^ actualRoleMenuExponent d D) + 1)).image
    (fun e => 2 ^ e)).filter
    (fun M => reductionIndexBound C d lam ≤ M ∧ M ≤ lam ^ actualRoleMenuExponent d D)

theorem mem_actualRoleSourceMenu_iff (C d D lam M : ℕ) :
    M ∈ actualRoleSourceMenu C d D lam ↔
      (∃ e, M = 2 ^ e) ∧ reductionIndexBound C d lam ≤ M ∧
        M ≤ lam ^ actualRoleMenuExponent d D := by
  constructor
  · intro h
    obtain ⟨hmem, hlo, hhi⟩ := Finset.mem_filter.mp h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨e, he.symm⟩, hlo, hhi⟩
  · rintro ⟨⟨e, rfl⟩, hlo, hhi⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨e, ?_, rfl⟩, hlo, hhi⟩
    exact Finset.mem_range.mpr (by
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) hhi
      omega)

/-- Floor division of the dyadic exponent replaces the real-root argument. -/
theorem actualRole_integer_root_bracket (e s : ℕ) (hs : 0 < s) :
    (2 ^ (e / s)) ^ s ≤ 2 ^ e ∧
      2 ^ e < (2 * 2 ^ (e / s)) ^ s := by
  constructor
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e s)
  · rw [show 2 * 2 ^ (e / s) = 2 ^ (e / s + 1) by
      rw [pow_succ]; omega, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide)
      (by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ e hs)

/-- Constants in p(lam) are absorbed without changing the menu exponent. -/
theorem actualRole_polynomial_lower_bound (C d D N lam : ℕ)
    (hd : 1 ≤ d) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hC : C * 2 ^ d ≤ N) (hlam : lam ≤ N ^ D) :
    reductionIndexBound C d lam ≤ N ^ (2 * d * D) := by
  have hpos : 1 ≤ N ^ D := Nat.one_le_pow D N hN
  have hbase : lam + 1 ≤ 2 * N ^ D := by omega
  have hpow := Nat.pow_le_pow_left hbase d
  have hdegree : D * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hcoef : C * 2 ^ d ≤ N ^ (D * d) :=
    le_trans hC (Nat.le_self_pow hdegree N)
  calc
    reductionIndexBound C d lam ≤ C * (2 * N ^ D) ^ d :=
      Nat.mul_le_mul_left C hpow
    _ = (C * 2 ^ d) * N ^ (D * d) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ N ^ (D * d) * N ^ (D * d) :=
      Nat.mul_le_mul_right _ hcoef
    _ = N ^ (2 * d * D) := by rw [← pow_add]; congr 1; ring

/-- The extra two powers in E absorb the dyadic bracket constant. -/
theorem actualRole_polynomial_upper_bound (s N lam M : ℕ)
    (hs : 2 ^ s ≤ N) (hlam : N ≤ lam)
    (hM : M < (2 * N) ^ s) : M ≤ lam ^ (s + 2) := by
  have hcoef : 2 ^ s ≤ N ^ 2 := le_trans hs (Nat.le_self_pow (by decide) N)
  calc
    M ≤ (2 * N) ^ s := Nat.le_of_lt hM
    _ = 2 ^ s * N ^ s := mul_pow _ _ _
    _ ≤ N ^ 2 * N ^ s := Nat.mul_le_mul_right _ hcoef
    _ = N ^ (s + 2) := by rw [← pow_add, Nat.add_comm]
    _ ≤ lam ^ (s + 2) := Nat.pow_le_pow_left hlam _

/-- An intentionally oversized threshold keeps the coverage proof elementary. -/
def actualRoleCoverageThreshold (C d D cutoff : ℕ) : ℕ :=
  2 ^ ((2 * d * D) * (C * 2 ^ d + 2 ^ (2 * d * D) + cutoff + 16))

/-- Every sufficiently large dyadic target appears at an actual protected role.
Only eventual bounds at legal dyadic N are used; kappa need not be monotone,
injective, computable, or bounded at any other input. -/
theorem every_large_dyadic_in_actualRoleSourceMenu
    (C d D cutoff : ℕ) (kappa : ℕ → ℕ)
    (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hrole : ∀ N, ActualRoleLegalIndex N → cutoff ≤ N →
      N ≤ kappa N ∧ kappa N ≤ N ^ D)
    (M : ℕ) (hdyadic : ∃ e, M = 2 ^ e)
    (hM : actualRoleCoverageThreshold C d D cutoff ≤ M) :
    ∃ N, ActualRoleLegalIndex N ∧ cutoff ≤ N ∧
      M ∈ actualRoleSourceMenu C d D (kappa N) := by
  obtain ⟨e, rfl⟩ := hdyadic
  let s := 2 * d * D
  let T := C * 2 ^ d + 2 ^ s + cutoff + 16
  let N := 2 ^ (e / s)
  have hs : 0 < s := by dsimp [s]; positivity
  have he : s * T ≤ e :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hM
  have hquot : T ≤ e / s := (Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm] using he)
  have hTN : T ≤ N := le_trans hquot (Nat.le_of_lt Nat.lt_two_pow_self)
  change C * 2 ^ d + 2 ^ s + cutoff + 16 ≤ N at hTN
  have htwopos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hlegal : ActualRoleLegalIndex N := ⟨by omega, ⟨e / s, rfl⟩⟩
  have hcut : cutoff ≤ N := by omega
  obtain ⟨hlo, hhi⟩ := hrole N hlegal hcut
  obtain ⟨hbrlo, hbrhi⟩ := actualRole_integer_root_bracket e s hs
  refine ⟨N, hlegal, hcut, (mem_actualRoleSourceMenu_iff C d D (kappa N) _).mpr
    ⟨⟨e, rfl⟩, ?_, ?_⟩⟩
  · exact le_trans (actualRole_polynomial_lower_bound C d D N (kappa N) hd hD
      (by have := hlegal.1; omega) (by omega) hhi) hbrlo
  · exact actualRole_polynomial_upper_bound s N (kappa N) (2 ^ e)
      (by omega) hlo hbrhi

/-- The set of actually protected primitive indices, not an arbitrary sparse
set asserted to have coverage. -/
def actualRoleIndices (kappa : ℕ → ℕ) : Set ℕ :=
  {lam | ∃ N, ActualRoleLegalIndex N ∧ kappa N = lam}

/-- Infinitely many good dyadic source sizes force infinitely many protected
primitive indices whose menu contains a good size, above any chosen cutoff.
No density or decidability assumption on G is used. -/
theorem infinite_sparse_good_actualRole_indices_above_cutoff
    (C d D roleCutoff cutoff : ℕ) (kappa : ℕ → ℕ) (G : Set ℕ)
    (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
      N ≤ kappa N ∧ kappa N ≤ N ^ D)
    (hG : G.Infinite) (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e) :
    {lam | cutoff ≤ lam ∧ lam ∈ actualRoleIndices kappa ∧
      ∃ M ∈ G, M ∈ actualRoleSourceMenu C d D lam}.Infinite := by
  let T := actualRoleCoverageThreshold C d D (max roleCutoff cutoff)
  have htail : (G \ Set.Iio T).Infinite := hG.sdiff (Set.finite_Iio T)
  intro hfinite
  have hbounded := hfinite.biUnion (fun lam _ => Set.finite_Iic
    (lam ^ actualRoleMenuExponent d D))
  apply htail
  apply hbounded.subset
  intro M hM
  obtain ⟨N, hlegal, hcut, hmenu⟩ := every_large_dyadic_in_actualRoleSourceMenu
    C d D (max roleCutoff cutoff) kappa hd hD
    (fun n hn hc => hrole n hn (le_trans (le_max_left _ _) hc))
    M (hdyadic M hM.1) (show T ≤ M by simpa using hM.2)
  have hNcut : roleCutoff ≤ N := le_trans (le_max_left _ _) hcut
  have hlam : cutoff ≤ kappa N := le_trans
    (le_trans (le_max_right _ _) hcut) (hrole N hlegal hNcut).1
  apply Set.mem_iUnion.mpr ⟨kappa N, ?_⟩
  apply Set.mem_iUnion.mpr ⟨⟨hlam, ⟨N, hlegal, rfl⟩, M, hM.1, hmenu⟩, ?_⟩
  exact ((mem_actualRoleSourceMenu_iff C d D (kappa N) M).mp hmenu).2.2

/-- The no-cutoff form of actual-role sparse coverage. -/
theorem infinite_sparse_good_actualRole_indices
    (C d D roleCutoff : ℕ) (kappa : ℕ → ℕ) (G : Set ℕ)
    (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
      N ≤ kappa N ∧ kappa N ≤ N ^ D)
    (hG : G.Infinite) (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e) :
    {lam | lam ∈ actualRoleIndices kappa ∧
      ∃ M ∈ G, M ∈ actualRoleSourceMenu C d D lam}.Infinite := by
  simpa using infinite_sparse_good_actualRole_indices_above_cutoff
    C d D roleCutoff 0 kappa G hd hD hrole hG hdyadic

/-- The menu has at most one entry per binary exponent. -/
theorem actualRoleSourceMenu_card_le_log_power (C d D lam : ℕ) :
    (actualRoleSourceMenu C d D lam).card ≤
      Nat.log 2 (lam ^ actualRoleMenuExponent d D) + 1 := by
  exact le_trans (Finset.card_filter_le _ _)
    (le_trans Finset.card_image_le (by simp))

/-- An explicit O(log(lam + 1)) cardinality bound, with constant depending only
on the fixed reduction degrees d and D. -/
theorem actualRoleSourceMenu_card_le_log (C d D lam : ℕ) :
    (actualRoleSourceMenu C d D lam).card ≤
      (actualRoleMenuExponent d D + 1) * (Nat.log 2 lam + 1) := by
  let E := actualRoleMenuExponent d D
  have hbase : lam ≤ 2 ^ (Nat.log 2 lam + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) lam)
  have hpow := Nat.pow_le_pow_left hbase E
  rw [← pow_mul] at hpow
  have hlog := Nat.log_mono_right (b := 2) hpow
  rw [Nat.log_pow (by decide)] at hlog
  have hcard := actualRoleSourceMenu_card_le_log_power C d D lam
  change (actualRoleSourceMenu C d D lam).card ≤ (E + 1) * (Nat.log 2 lam + 1)
  change (actualRoleSourceMenu C d D lam).card ≤ Nat.log 2 (lam ^ E) + 1 at hcard
  nlinarith

/-- A linear envelope suffices when turning the logarithmic count into an
ordinary polynomial resource bound. -/
theorem actualRoleSourceMenu_card_le_linear (C d D lam : ℕ) :
    (actualRoleSourceMenu C d D lam).card ≤
      (actualRoleMenuExponent d D + 1) * (lam + 1) := by
  exact le_trans (actualRoleSourceMenu_card_le_log C d D lam)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self 2 lam) 1))

/-- Each menu entry preserves an arbitrary fixed polynomial cost in M and lam.
This charges dense input size, runtime, or index-dependent classical advice
once that individual cost is supplied. -/
theorem actualRoleSourceMenu_entry_polynomial_cost
    (C d D lam M A k j : ℕ) (hM : M ∈ actualRoleSourceMenu C d D lam) :
    A * (M + 1) ^ k * (lam + 1) ^ j ≤
      A * 2 ^ k * (lam + 1) ^ (actualRoleMenuExponent d D * k + j) := by
  let E := actualRoleMenuExponent d D
  have hupper := ((mem_actualRoleSourceMenu_iff C d D lam M).mp hM).2.2
  change M ≤ lam ^ E at hupper
  have hpow : lam ^ E ≤ (lam + 1) ^ E := Nat.pow_le_pow_left (by omega) E
  have hpos : 1 ≤ (lam + 1) ^ E := Nat.one_le_pow E _ (by omega)
  have hbase : M + 1 ≤ 2 * (lam + 1) ^ E := by omega
  have hcost := Nat.mul_le_mul_right ((lam + 1) ^ j)
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase k))
  simpa only [mul_pow, ← pow_mul, pow_add, mul_assoc] using hcost

/-- Summing all menu runtime/advice costs remains a fixed polynomial in lam.
The menu is fixed independently of G, including all entries and their advice. -/
theorem actualRoleSourceMenu_sum_polynomial_cost (C d D lam A k j : ℕ) :
    (∑ M ∈ actualRoleSourceMenu C d D lam, A * (M + 1) ^ k * (lam + 1) ^ j) ≤
      (actualRoleMenuExponent d D + 1) * A * 2 ^ k *
        (lam + 1) ^ (actualRoleMenuExponent d D * k + j + 1) := by
  let B := A * 2 ^ k * (lam + 1) ^ (actualRoleMenuExponent d D * k + j)
  have hsum : (∑ M ∈ actualRoleSourceMenu C d D lam,
      A * (M + 1) ^ k * (lam + 1) ^ j) ≤
      (actualRoleSourceMenu C d D lam).card * B := by
    calc
      _ ≤ ∑ _M ∈ actualRoleSourceMenu C d D lam, B :=
        Finset.sum_le_sum (fun M hM =>
          actualRoleSourceMenu_entry_polynomial_cost C d D lam M A k j hM)
      _ = _ := by simp
  apply le_trans hsum
  have hcard := Nat.mul_le_mul_right B (actualRoleSourceMenu_card_le_linear C d D lam)
  simpa only [B, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hcard

/-- Security restricted to the actual protected primitive-index collection.
It makes no assertion about the advantage at any other primitive index. -/
def NegligibleOnProtectedRoles (kappa : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ L : ℕ, ∀ lam, L ≤ lam → lam ∈ actualRoleIndices kappa →
    |f lam| ≤ 1 / ((lam : ℝ) + 1) ^ k

theorem negligible_implies_negligibleOnProtectedRoles (kappa : ℕ → ℕ)
    {f : ℕ → ℝ} (hf : Negligible f) : NegligibleOnProtectedRoles kappa f := by
  intro k
  obtain ⟨L, hL⟩ := hf k
  exact ⟨L, fun lam hlam _ => hL lam hlam⟩

theorem negligibleOnProtectedRoles_constant_gap_finite
    {kappa : ℕ → ℕ} {f : ℕ → ℝ} (hf : NegligibleOnProtectedRoles kappa f) :
    {lam | lam ∈ actualRoleIndices kappa ∧ (2 / 3 : ℝ) ≤ |f lam|}.Finite := by
  obtain ⟨L, hL⟩ := hf 1
  apply (Set.finite_Iio (max L 2)).subset
  intro lam hlam
  change lam < max L 2
  by_contra hsmall
  have hlarge : max L 2 ≤ lam := by omega
  have hb := hL lam (le_trans (le_max_left _ _) hlarge) hlam.1
  have htwo : (2 : ℝ) ≤ lam := by exact_mod_cast le_trans (le_max_right L 2) hlarge
  have hthird : (1 : ℝ) / ((lam : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [pow_one] at hb
  have hgap := hlam.2
  linarith

/-- §10.4 source exclusion using security only on actual roles. The actual
menu distinguisher's constant gap is an explicit algorithmic premise; this
arithmetic theorem does not construct the NP-to-source reduction or infer
cryptographic security from worst-case NP-hardness. -/
theorem actualRole_sparse_source_exclusion_from_receiver_security
    (C d D roleCutoff cutoff : ℕ) (kappa : ℕ → ℕ) (G : Set ℕ)
    (receiverAdvantage : ℕ → ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hrole : ∀ N, ActualRoleLegalIndex N → roleCutoff ≤ N →
      N ≤ kappa N ∧ kappa N ≤ N ^ D)
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e)
    (hsecurity : NegligibleOnProtectedRoles kappa receiverAdvantage)
    (hreduction : ∀ lam, lam ∈ actualRoleIndices kappa → cutoff ≤ lam →
      (∃ M ∈ G, M ∈ actualRoleSourceMenu C d D lam) →
        (2 / 3 : ℝ) ≤ |receiverAdvantage lam|) : G.Finite := by
  by_contra hG
  have hinf := infinite_sparse_good_actualRole_indices_above_cutoff
    C d D roleCutoff cutoff kappa G hd hD hrole hG hdyadic
  apply hinf
  exact (negligibleOnProtectedRoles_constant_gap_finite hsecurity).subset
    (fun lam hlam => ⟨hlam.2.1, hreduction lam hlam.2.1 hlam.1 hlam.2.2⟩)

end NuSeal
