import Paper.Foundations.RealInput.RealOrder
import Paper.Foundations.EffectiveCuts.CompleteLevels
import Paper.Foundations.Safe.DecisionQueries

/-! # Rational equality reduces to equality of the endpoints -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem perfect_equality (h : MNYCompression) (q : Computes Zero query) :
    ManyOne Perfect Equality := by
  obtain ⟨Y,hy,he⟩ := low_equality
  obtain ⟨Z,hz,hf⟩ := (equality_hardness h).reduce (high_level q) threshold_equal
  refine ⟨_,hy.union hz,fun p => ?_⟩
  change p.1.a = (p.2:ℝ) ↔ ((Y p).union (Z p)).v = 0
  rw [le_antisymm_iff,Graph.union_gap]
  change Low p ∧ High p ↔ _
  rw [he,hf,Equality,Equality]
  constructor
  · rintro ⟨hl,hr⟩
    rw [hl,hr,add_zero]
  · intro hv
    constructor <;> linarith [(Y p).gap_nonneg,(Z p).gap_nonneg]

theorem reduction_chain (h : MNYCompression) (r : RealInput.Ordinary) :
    ManyOne Low Perfect ∧ ManyOne Perfect Equality := by
  exact ⟨low_perfect,perfect_equality h (RealInput.finite_order r)⟩

end BoundaryDomains.Effective
