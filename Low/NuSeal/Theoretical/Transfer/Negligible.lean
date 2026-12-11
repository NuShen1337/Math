import Theoretical.Transfer.SparseCoverage
import MathlibImports

namespace NuSeal

/-- Uniform inverse-polynomial decay. Using n+1 also makes the finite prefix
total; its values are immaterial to the asymptotic security statement. -/
def Negligible (f : Nat → ℝ) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → |f n| ≤ 1 / ((n : ℝ) + 1) ^ k

theorem negligible_of_eventually_abs_le {f g : Nat → ℝ}
    (hg : Negligible g) (N₀ : Nat) (hfg : ∀ n, N₀ ≤ n → |f n| ≤ |g n|) :
    Negligible f := by
  intro k
  obtain ⟨N, hN⟩ := hg k
  refine ⟨max N N₀, ?_⟩
  intro n hn
  exact le_trans (hfg n (le_trans (le_max_right _ _) hn))
    (hN n (le_trans (le_max_left _ _) hn))

theorem negligible_role_transfer {f : Nat → ℝ} (hf : Negligible f)
    (role : Nat → Nat) (N₀ : Nat) (hrole : ∀ n, N₀ ≤ n → n ≤ role n) :
    Negligible (fun n => f (role n)) := by
  intro k
  obtain ⟨N, hN⟩ := hf k
  refine ⟨max N N₀, ?_⟩
  intro n hn
  have hr := hrole n (le_trans (le_max_right _ _) hn)
  have hbound := hN (role n) (le_trans (le_trans (le_max_left _ _) hn) hr)
  have hbase : (n : ℝ) + 1 ≤ (role n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hr 1
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hbase k
  apply le_trans hbound
  exact one_div_le_one_div_of_le (by positivity) hp

/-- Multiplication by a fixed polynomial resource envelope preserves decay. -/
theorem negligible_mul_polynomial {f : Nat → ℝ} (hf : Negligible f) (C d : Nat) :
    Negligible (fun n => (C : ℝ) * ((n : ℝ) + 1) ^ d * f n) := by
  intro k
  obtain ⟨N, hN⟩ := hf (k + d + 1)
  refine ⟨max N C, ?_⟩
  intro n hn
  have hc : (C : ℝ) ≤ (n : ℝ) + 1 := by
    have hcn : C ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (by omega : C ≤ n + 1)
  have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := mul_le_mul_of_nonneg_left (hN n (le_trans (le_max_left _ _) hn))
    (show 0 ≤ (C : ℝ) * ((n : ℝ) + 1) ^ d by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg C),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ d)]
  apply le_trans h
  have heq : (C : ℝ) * ((n : ℝ) + 1) ^ d * (1 / ((n : ℝ) + 1) ^ (k + d + 1)) =
      ((C : ℝ) / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1) ^ k) := by
    rw [show k + d + 1 = d + k + 1 by omega, pow_add, pow_add]
    field_simp [ne_of_gt hb]
  rw [heq]
  have hc' := (div_le_one hb).mpr hc
  simpa using mul_le_mul_of_nonneg_right hc'
    (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ k)

theorem negligible_add {f g : Nat → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun n => f n + g n) := by
  intro k
  obtain ⟨Nf, hNf⟩ := hf (k + 1)
  obtain ⟨Ng, hNg⟩ := hg (k + 1)
  refine ⟨max (max Nf Ng) 1, ?_⟩
  intro n hn
  have hf' := hNf n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have hg' := hNg n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
  have hh : (2 : ℝ) / ((n : ℝ) + 1) ^ (k + 1) ≤ 1 / ((n : ℝ) + 1) ^ k := by
    rw [pow_succ]
    apply (div_le_div_iff₀ (mul_pos (pow_pos hb k) hb) (pow_pos hb k)).mpr
    nlinarith [pow_pos hb k]
  have hh' : 2 * (1 / ((n : ℝ) + 1) ^ (k + 1)) ≤ 1 / ((n : ℝ) + 1) ^ k := by
    simpa only [mul_one_div] using hh
  exact le_trans (abs_add_le _ _) (by linarith)

/-- The maximum context is a mathematical choice inside one fixed finite
resource envelope. It need not be computed by any reduction. -/
noncomputable def worstContext {I : Nat → Type*} [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] (advantage : ∀ n, I n → ℝ) (n : Nat) : I n := by
  classical
  exact Classical.choose (Finset.exists_max_image Finset.univ (advantage n) Finset.univ_nonempty)

noncomputable def finiteAdvantageEnvelope {I : Nat → Type*} [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] (advantage : ∀ n, I n → ℝ) (n : Nat) : ℝ :=
  advantage n (worstContext advantage n)

theorem advantage_le_finiteEnvelope {I : Nat → Type*} [∀ n, Fintype (I n)]
    [∀ n, Nonempty (I n)] (advantage : ∀ n, I n → ℝ) (n : Nat) (i : I n) :
    advantage n i ≤ finiteAdvantageEnvelope advantage n := by
  classical
  exact (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (advantage n) Finset.univ_nonempty)).2 i
      (Finset.mem_univ i)

/-- Nonuniform security of every allowed context sequence implies a uniform
finite-envelope bound. The same envelope I(n) must apply at every length. -/
theorem nonuniform_security_implies_uniform_envelope
    {I : Nat → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (advantage : ∀ n, I n → ℝ)
    (hsecurity : ∀ profile : ∀ n, I n, Negligible (fun n => advantage n (profile n))) :
    Negligible (finiteAdvantageEnvelope advantage) :=
  hsecurity (worstContext advantage)

theorem negligible_constant_gap_finite {f : Nat → ℝ} (hf : Negligible f) :
    {n | (2 / 3 : ℝ) ≤ |f n|}.Finite := by
  obtain ⟨N, hN⟩ := hf 1
  apply (Set.finite_Iio (max N 2)).subset
  intro n hgap
  change n < max N 2
  by_contra hn
  have hn' : max N 2 ≤ n := by omega
  have hb := hN n (le_trans (le_max_left _ _) hn')
  have htwo : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 2) hn'
  have hthird : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 3 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  simp only [pow_one] at hb
  change (2 / 3 : ℝ) ≤ |f n| at hgap
  linarith

/-- The unrestricted-index source-exclusion logic. The reduction's constant
OT gap remains an explicit algorithmic obligation, and negligible receiver
advantage is the accepted primitive security premise. No NP-only hardness
argument is substituted for that premise. -/
theorem sparse_source_exclusion_from_receiver_security
    (C d cutoff : Nat) (G : Set Nat) (receiverAdvantage : Nat → ℝ)
    (hC : 1 ≤ C) (hd : 1 ≤ d)
    (hdyadic : ∀ M ∈ G, ∃ e, M = 2 ^ e)
    (hsecurity : Negligible receiverAdvantage)
    (hreduction : ∀ n, cutoff ≤ n → paddedSourceIndex C d n ∈ G →
      (2 / 3 : ℝ) ≤ |receiverAdvantage n|) : G.Finite := by
  by_contra hG
  have hinf := infinite_sparse_good_indices_above_cutoff C d cutoff G hC hd hG hdyadic
  apply hinf
  exact (negligible_constant_gap_finite hsecurity).subset
    (fun n hn => hreduction n hn.1 hn.2)

end NuSeal
