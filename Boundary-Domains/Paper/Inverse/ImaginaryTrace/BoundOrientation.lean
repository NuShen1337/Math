import Paper.Inverse.ImaginaryTrace.CornerRank
import Paper.Inverse.ImaginaryTrace.CommonOrientation

/-! # A positive imaginary unit in one fixed quotient corner with a bound for every residual -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem quotient_joint_corner {N : κ → Bool → ℕ} {t : κ → Bool → ℚ} {h : κ → Expr ι}
    {X : JointVars ι κ → D.Space} (hx : ∀ v, X v ∈ unitary D.Space)
    (hc : ∀ j, ringValue (scalars D) X (jointTests N t ε h j) = 0) :
    ∃ (F : FrameChoice D) (bar : Bool) (Z : JointVars ι κ → F.target.Space),
      (∀ v, Commute (D.reduce F.projection) (X v)) ∧
      X imaginaryUnit * D.reduce F.projection =
        (if bar then -Complex.I else Complex.I) • D.reduce F.projection ∧
      (∀ v, Z v ∈ unitary F.target.Space) ∧
      Z imaginaryUnit = algebraMap ℂ F.target.Space Complex.I ∧
      (∀ j, ringValue (scalars F.target) Z (jointTests N t ε h j) = 0) ∧
      (∀ (f : Expr (JointVars ι κ)) A, D.reduce A = ringValue (scalars D) X f →
        F.target.reduce (F.oriented bar A) = ringValue (scalars F.target) Z f) ∧
      ∀ f, F.target.rk (Matrix.of fun _ _ : Unit => ringValue (scalars F.target) Z f) ≤
        2 * D.rk (Matrix.of fun _ _ : Unit => ringValue (scalars D) X f) := by
  obtain ⟨hs,ht⟩ := central_relations (scalars D) (X := X) imaginaryUnit
    (hc (.inr (.inl ()))) (fun i => hc (.inr (.inr i)))
  obtain ⟨F,bar,Z,hP,hJ,hZ,hI,he⟩ := read_witnesses _ hx hs ht
  refine ⟨F,bar,Z,hP,hJ,hZ,hI,?_,he,?_⟩
  · intro j
    exact (he _ 0 (by rw [map_zero,hc])).symm.trans (read_zero F bar)
  · intro f
    obtain ⟨A,hA⟩ := reduce_onto D (ringValue (scalars D) X f)
    have hr := quotient_corner_rank F bar A
    rwa [he _ A hA,hA] at hr

end BoundaryDomains.Moment
