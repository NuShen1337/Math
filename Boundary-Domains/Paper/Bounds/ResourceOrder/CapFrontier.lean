import Statement.Bounds.ResourceOrder.GapProfiles
import Theoretical.Bounds.ResourceOrder.JointDrops

/-! # The frontier is the graph of a finite set of drops -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

variable {X : Type*}

theorem joint_caps (A : Experiment X) (q : X → ℕ) (z t : ℝ) :
    (∀ d b : ℕ, (A.denominator q z t d ≤ b ↔ A.meets q z t d b) ∧
      (A.meets q z t d b ↔ A.orderAt q z t b ≤ d)) ∧
    Antitone (A.denominator q z t) ∧ Antitone (A.orderAt q z t) ∧
    {p : ℕ × ℕ | A.efficient q z t p.1 p.2}.Finite ∧
    (∀ d b : ℕ, A.efficient q z t d b ↔
      A.denominator q z t d = b ∧ A.denominator q z t d < A.denominator q z t (d-1)) := by
  exact ⟨fun _ _ => ⟨denominator_le,orderAt_le.symm⟩,(A.cap_antitone q z t).1,
    (A.cap_antitone q z t).2,A.efficient_finite q z t,fun _ _ => drop_iff⟩

theorem two_caps (d b : ℕ) : twoOrders.meets twoPrices 0 1 d b ↔
    4 ≤ d ∧ 10 ≤ b ∨ 12 ≤ d ∧ 2 ≤ b := by
  unfold meets
  rw [Bool.exists_bool]
  simp only [twoOrders,twoPrices,Bool.false_eq_true,ite_false,ite_true,le_refl,and_self,
    and_true]
  norm_cast
  omega

theorem conflicting_minima :
    (∀ d b : ℕ, twoOrders.efficient twoPrices 0 1 d b ↔
      d = 4 ∧ b = 10 ∨ d = 12 ∧ b = 2) ∧
    ¬ twoOrders.meets twoPrices 0 1 4 2 := by
  refine ⟨?_,by rw [two_caps]; omega⟩
  intro d b
  simp only [efficient,two_caps]
  constructor
  · rintro ⟨h,m⟩
    rcases h with ⟨a,c⟩|⟨a,c⟩
    · have := m 4 10 a c (by omega)
      omega
    · have := m 12 2 a c (by omega)
      omega
  · intro h
    exact ⟨by omega,fun i j hi hj a => by omega⟩

end BoundaryDomains.Bounds.Experiment
