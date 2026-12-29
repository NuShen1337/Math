import Theoretical.Foundations.GroupActions.FixedPair
import Theoretical.Foundations.GroupActions.OffsetRank

/-! # Bounding all three relative energies for one common choice of invariant forms -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

theorem rank_symm (A B : Sq d) : (A-B).rank = (B-A).rank := by
  rw [← RankCost.neg,neg_sub]

theorem Adjacent.reverse {δ : ℝ} (h : Adjacent i j ρ σ δ) : Adjacent j i σ ρ δ := by
  intro x
  rw [rank_symm]
  exact h x

theorem energy_comm (A B : Sq d) : energy A B = energy B A := by
  rw [energy,energy,add_comm A B,← neg_sub B A,neg_mul,trSquare,trSquare,neg_mul_neg]

theorem energy_pos {A B : Sq d} (ha : A.PosDef) (hb : B.PosDef) : 0 ≤ energy A B := by
  obtain ⟨J,hJ,he⟩ := congruence_normalizer ha
  rw [← energy_congr hJ,he]
  exact energy_nonnegative (pull_positive hJ hb)

theorem energy_self (A : Sq d) : energy A A = 0 := by
  simp [energy,trSquare]

theorem root_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    8*(Real.sqrt a + Real.sqrt b + Real.sqrt c) ≤ 14*Real.sqrt (a+b+c) := by
  have hh : (Real.sqrt a + Real.sqrt b + Real.sqrt c)^2 ≤ 3*(a+b+c) := by
    nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,
      sq_nonneg (Real.sqrt a - Real.sqrt b),sq_nonneg (Real.sqrt a - Real.sqrt c),
      sq_nonneg (Real.sqrt b - Real.sqrt c)]
  nlinarith [Real.sqrt_nonneg (a+b+c),Real.sq_sqrt (show 0 ≤ a+b+c by linarith)]

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.cross_bound (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j τ ρ δ)
    {A B C : Sq d} (ha : Admissible ρ A) (hb : Admissible σ B) (hk : Admissible τ C)
    (hs : Stationary ρ A B C η) :
    cross A B C ≤ 4*η + (energy A B+energy A C)/92160 +
      4*Real.sqrt δ*(Real.sqrt (energy A B)+Real.sqrt (energy A C)) := by
  obtain ⟨J,hJ,he⟩ := congruence_normalizer ha.1
  have h₀ : pull J A = 1 := he
  have h1 := transported_isometric ha.2 hJ h₀
  obtain ⟨h2,_,e2⟩ := offset_bounds (pull_positive hJ hb.1)
  obtain ⟨h3,_,e3⟩ := offset_bounds (pull_positive hJ hk.1)
  have e4 : energy 1 (pull J B) = energy A B := by rw [← h₀]; exact energy_congr hJ A B
  have e5 : energy 1 (pull J C) = energy A C := by rw [← h₀]; exact energy_congr hJ A C
  have hi (x : X) := near_transport (i x) ha.2 hb.1 (hb.2 (j x)) hJ h₀ (ht x)
  have hj (x : X) := near_transport (j x) ha.2 hk.1 (hk.2 (i x)) hJ h₀ (hu.reverse x)
  have hm := hc.near_inner h1 hp hn hbnd h2 h3 hd hi hj
  have hec : cross A B C = tprod (offset (pull J B)) (offset (pull J C)) := by
    rw [← cross_congr hJ,he]
    simp only [cross,center,Matrix.one_mul,tprod,offset,pull]
  rw [e2,e3,e4,e5] at hm
  rw [hec]
  linarith [hs J hJ h₀]

theorem CentralPair.common_forms (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η)
    (ht : Adjacent i j ρ σ δ) (hu : Adjacent i j σ τ δ) (hv : Adjacent i j τ ρ δ) :
    ∃ A B C, Admissible ρ A ∧ Admissible σ B ∧ Admissible τ C ∧
      energy A B + energy B C + energy C A ≤ 2^42*(δ+η) := by
  obtain ⟨A,B,C,ha,hb,hk,h1,h2,h3⟩ := stationary_triple ρ σ τ he
  refine ⟨A,B,C,ha,hb,hk,?_⟩
  have h₁ := hc.cross_bound hp hn hbnd hd ht hv ha hb hk h1
  have h₂ := hc.cross_bound hp hn hbnd hd hu ht hb hk ha h2
  have h₃ := hc.cross_bound hp hn hbnd hd hv hu hk ha hb h3
  rw [energy_comm A C] at h₁
  rw [energy_comm B A] at h₂
  rw [energy_comm C B] at h₃
  have hma := energy_pos ha.1 hb.1
  have hmb := energy_pos hb.1 hk.1
  have hmc := energy_pos hk.1 ha.1
  have hm := mul_le_mul_of_nonneg_left (root_sum hma hmb hmc) (Real.sqrt_nonneg δ)
  let E := energy A B + energy B C + energy C A
  have hE : 0 ≤ E := add_nonneg (add_nonneg hma hmb) hmc
  refine trace_to_metric (err := Real.sqrt δ * Real.sqrt E) ha.1 hb.1 hk.1 hd he.le ?_ ?_
  · unfold E
    linarith
  · rw [mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hE]

end BoundaryDomains.Forms
