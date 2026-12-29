import Paper.Inverse.Assembly.Tolerance

/-! # Natural density of the orders at a cap -/

noncomputable section
namespace BoundaryDomains

open Filter
open scoped Classical Topology

variable {P : ℕ → Prop} {g N : ℕ}

/-- Count in the interval from 1 to n. Once the period starts, the
discrepancy from the count of positive multiples stays constant. -/
theorem tail_count (h : ∀ d ≥ N, P d ↔ g ∣ d) {n : ℕ} (hn : N ≤ n) :
    Nat.count (fun i => P (i+1)) n + N/g =
      n/g + Nat.count (fun i => P (i+1)) N := by
  induction n,hn using Nat.le_induction with
  | base => exact Nat.add_comm _ _
  | succ n hn ih =>
    rw [Nat.count_succ,Nat.succ_div]
    simp only [h (n+1) (by omega)]
    omega

theorem tail_density (hg : 0 < g) (h : ∀ d ≥ N, P d ↔ g ∣ d) :
    Tendsto (fun n => (Nat.count (fun i => P (i+1)) n : ℝ) / n) atTop
      (𝓝 (1/(g:ℝ))) := by
  let c := fun n => Nat.count (fun i => P (i+1)) n
  let b := (c N : ℝ) - ↑(N/g : ℕ)
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_mod_div_atTop_nhds_zero_nat hg)).div_const (g : ℝ)
  have h₂ := h₁.add (tendsto_const_div_atTop_nhds_zero_nat b)
  rw [sub_zero,add_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
  change (1 - ↑(n%g : ℕ)/(n : ℝ)) / g + b / n = (c n : ℝ) / n
  have eq₁ : (c n : ℝ) + ↑(N/g : ℕ) = ↑(n/g : ℕ) + (c N : ℝ) := by
    exact_mod_cast tail_count h hn
  have eq₂ : ↑(n%g : ℕ)+(g:ℝ)*↑(n/g : ℕ) = n := by exact_mod_cast Nat.mod_add_div n g
  have hc : (c n : ℝ) = ↑(n/g : ℕ) + b := by unfold b; linarith
  rw [hc]
  field_simp
  linarith

/-- The representative in residue j may be taken at N g + j. The
choice works simultaneously for all residues and all later orders. -/
theorem residual_list {f : ℕ → ℕ} (hg : 0 < g) (hp : TailPeriod f g)
    (hz : ∀ d ≥ N, f d = 0 ↔ g ∣ d) :
    ∃ l : ℕ → ℕ, (∀ j < g, l j = 0 ↔ j = 0) ∧
      ∃ M, ∀ d ≥ M, f d = l (d%g) := by
  obtain ⟨R,hr⟩ := hp
  let K := max N R
  have hl : K ≤ K*g := by simpa using Nat.mul_le_mul_left K hg
  have hn : N ≤ K*g := (le_max_left _ _).trans hl
  have hR : R ≤ K*g := (le_max_right _ _).trans hl
  refine ⟨fun j => f (K*g+j),fun j hj => ?_, K*g,fun d hd => ?_⟩
  · rw [hz _ (by omega),← Nat.dvd_add_iff_right (dvd_mul_left g K),
      Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt hj]
  · have ht := TailPeriod.iterate hr (n := K*g+d%g) (by omega) (d/g-K)
    have hK : K ≤ d/g := (Nat.le_div_iff_mul_le hg).mpr hd
    have hx : K*g+d%g+(d/g-K)*g = d := by
      calc
        _ = d%g + (K+(d/g-K))*g := by ring
        _ = d := by rw [Nat.add_sub_of_le hK,Nat.mul_comm (d/g),Nat.mod_add_div]
    rwa [hx] at ht

variable {V : Type*} [Fintype V] {E : V → V → Prop} {F : Coeff} {q d : ℕ} {z : ℝ}

/-- Subtraction in the integer deficit is exact under the score cap. -/
theorem score_deficit (hz : 0 ≤ z) (hd : 0 < d) (hq : optimum F E d z ≤ q) :
    optimum F E d z = (q : ℝ) - (deficit F E z q d : ℝ) / d := by
  rw [optimum_eq_peakRank _ _ _ hz] at hq ⊢
  have hdp : 0 < (d : ℝ) := by positivity
  have hl : peakRank F E z d ≤ q*d := by exact_mod_cast (div_le_iff₀ hdp).mp hq
  rw [deficit,Nat.cast_sub hl,Nat.cast_mul]
  field_simp
  ring

/-- Volume II, Theorem 11.1. The same gcd controls the period, the
residue list, the full orders and their natural density. -/
theorem exact_period (hz : 0 ≤ z) (hq : ∀ d, 0 < d → optimum F E d z ≤ q)
    (ex : ∃ d, Reaches F E z q d) :
    ∃ g : ℕ, 0 < g ∧ TailPeriod (deficit F E z q) g ∧
      (∀ p, TailPeriod (deficit F E z q) p → g ∣ p) ∧
      (∀ k : ℕ, k ∣ g ↔ ∀ m, Reaches F E z q m → k ∣ m) ∧
      Tendsto (fun n => (Nat.count (fun i => Reaches F E z q (i+1)) n : ℝ) / n)
        atTop (𝓝 (1/(g:ℝ))) ∧
      ∃ l : ℕ → ℕ, (∀ j < g, l j = 0 ↔ j = 0) ∧
        ∃ N, ∀ d ≥ N, (Reaches F E z q d ↔ g ∣ d) ∧
          deficit F E z q d = l (d%g) ∧
          optimum F E d z = (q : ℝ) - (l (d%g) : ℝ) / d := by
  obtain ⟨g,hg,hp,hmin,hdiv,N,ht⟩ := period_gcd hz ex
  have hzero (d) (hd : d ≥ N+1) : deficit F E z q d = 0 ↔ g ∣ d :=
    (deficit_zero_iff hz (by omega : 0 < d)).trans (ht _ (by omega))
  obtain ⟨l,hl,M,hm⟩ := residual_list hg hp hzero
  refine ⟨g,hg,hp,hmin,hdiv,tail_density hg ht,l,hl,max (N+1) M,fun d hd =>
    ⟨ht d (by omega),hm d (by omega),?_⟩⟩
  have hdp : 0 < d := by omega
  rw [← hm d (by omega),score_deficit hz hdp (hq d hdp)]

end BoundaryDomains
