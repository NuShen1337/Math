import Paper.Inverse.ImaginaryTrace.ImaginaryExtension

/-! # One shared central symbol and separate witness pairs for all the readings -/

noncomputable section
namespace BoundaryDomains.Moment

open Filter Topology Program Tracial RankRing
open scoped Classical ComplexOrder

variable {ι κ R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {X : ι → R} {ε t : ℚ}

theorem prescribed_joint_test (F : FiniteFactor τ) (hX : ∀ i, X i ∈ unitary R)
    (h : κ → Expr ι) (hε : 0 < ε) (t : κ → Bool → ℚ)
    (ht : ∀ k b, ‖(part (τ (ringValue (algebraMap ℂ R) X (h k))) b:ℂ) - (t k b:ℂ)‖ ≤
      (ε:ℝ)/3) :
    ∃ (N : κ → Bool → ℕ) (Y : JointVars ι κ → R), (∀ k b, 0 < N k b) ∧
      (∀ i, Y i ∈ unitary R) ∧ (∀ i, Y (original i) = X i) ∧
      Y imaginaryUnit = algebraMap ℂ R Complex.I ∧
      (∀ i, Commute (Y imaginaryUnit) (Y i)) ∧
      ∀ j, ringValue (algebraMap ℂ R) Y (jointTests N t ε h j) = 0 := by
  let A : Option ι → R := fun i => i.elim (algebraMap ℂ R Complex.I) X
  have ha : ∀ i, A i ∈ unitary R := by
    rintro (_|i)
    · exact (factor_i F).1
    · exact hX i
  have h₁ := fun k b => factored_components F A rfl (h k) b
  have hv (k : κ) (b : Bool) :
      ‖τ (ringValue (algebraMap ℂ R) A (component (h k) b)) - (t k b:ℂ)‖ ≤ (ε:ℝ)/3 := by
    rw [(h₁ k b).2]
    exact ht k b
  choose N V hN hV he hr _ using fun k b =>
    factor_mixed_test F ha (component (h k) b) (h₁ k b).1 hε (hv k b)
  let Y : JointVars ι κ → R :=
    Sum.elim A (fun i => V i.1 i.2.1 (.inr i.2.2))
  have hy (k : κ) (b : Bool) : Y ∘ route k b = V k b := by
    funext x
    rcases x with i|w
    · exact (congrFun (he k b) i).symm
    · rfl
  have hj : Y imaginaryUnit = algebraMap ℂ R Complex.I := rfl
  refine ⟨N,Y,hN,?_,fun _ => rfl,hj,fun i => by rw [hj]; exact Algebra.commutes _ _,?_⟩
  · rintro (i|⟨k,b,w⟩)
    · exact ha i
    · exact hV k b (.inr w)
  rintro (⟨k,b⟩|(_|i))
  · rw [jointTests,ring_rename,hy]
    exact hr k b
  · simp only [jointTests,ringValue,hj,(factor_i F).2,Rat.cast_one,map_one,neg_add_cancel]
  · simp only [jointTests,difference,ringValue,hj,Rat.cast_neg,Rat.cast_one,map_neg,map_one,
      neg_one_mul,Algebra.commutes Complex.I (Y i),add_neg_cancel]

theorem factor_joint_test (F : FiniteFactor τ) (hX : ∀ i, X i ∈ unitary R)
    (h : κ → Expr ι) (hε : 0 < ε) :
    ∃ (t : κ → Bool → ℚ) (N : κ → Bool → ℕ) (Y : JointVars ι κ → R),
      (∀ k b, ‖(part (τ (ringValue (algebraMap ℂ R) X (h k))) b:ℂ) - (t k b:ℂ)‖ <
        (ε:ℝ)/3) ∧ (∀ k b, 0 < N k b) ∧
      (∀ i, Y i ∈ unitary R) ∧ (∀ i, Y (original i) = X i) ∧
      Y imaginaryUnit = algebraMap ℂ R Complex.I ∧
      (∀ i, Commute (Y imaginaryUnit) (Y i)) ∧
      ∀ j, ringValue (algebraMap ℂ R) Y (jointTests N t ε h j) = 0 := by
  let A : Option ι → R := fun i => i.elim (algebraMap ℂ R Complex.I) X
  have hpart := fun k b => factored_components F A rfl (h k) b
  choose t ht using fun k b => factor_center F (hpart k b).1 hε
  have hT (k : κ) (b : Bool) :
      ‖(part (τ (ringValue (algebraMap ℂ R) X (h k))) b:ℂ) - (t k b:ℂ)‖ < (ε:ℝ)/3 := by
    have hc := ht k b
    rw [(hpart k b).2] at hc
    exact hc
  obtain ⟨N,Y,hY⟩ := prescribed_joint_test F hX h hε t (fun k b => (hT k b).le)
  exact ⟨t,N,Y,hT,hY⟩

end BoundaryDomains.Moment
