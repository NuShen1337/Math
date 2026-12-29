import Statement.Inverse.MixedApproximation.StarWords
import Theoretical.Inverse.ScalarOrientation.OrientedCorner
import Theoretical.Inverse.TraceNormalization.UniformEstimates

/-! # A unitary word and an algebraic linear combination lift in rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K R : Type} [Ring R] [StarRing R] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem word_unitary (X : I → R) (hx : ∀ v, X v ∈ unitary R) (w : StarWord I) :
    wordValue X w ∈ unitary R := by
  induction w with
  | nil => exact one_mem _
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    rw [wordValue]
    apply mul_mem _ ih
    split
    · exact ⟨by rw [star_star]; exact (hx i).2,by rw [star_star]; exact (hx i).1⟩
    · exact hx i

variable {D : Tower} {φ : R →+* D.Space} {X : I → R} {U : I → D.Rows}

omit [Algebra ℂ R] in
theorem word_lift (hφ : PreservesStar φ) (hu : ∀ v, D.reduce (U v) = φ (X v))
    (w : StarWord I) :
    D.reduce (fun i => wordValue (fun v => U v i) w) = φ (wordValue X w) := by
  induction w with
  | nil =>
    change D.reduce 1 = φ 1
    rw [map_one,map_one]
  | cons a w ih =>
    rcases a with ⟨v,b⟩
    have ht : D.reduce (if b then star (U v) else U v) = φ (if b then star (X v) else X v) := by
      split
      · rw [← reduce_star,hu,hφ]
      · exact hu v
    have he := congrArg₂ (· * ·) ht ih
    rw [← map_mul,← map_mul] at he
    cases b <;> exact he

theorem algebraic_word_lift (hφ : PreservesStar φ)
    (hs : ∀ z, IsAlgebraic ℚ z → φ (algebraMap ℂ R z) = algebraMap ℂ D.Space z)
    (hu : ∀ v, D.reduce (U v) = φ (X v)) {p : WordSum I} (hp : AlgebraicWords p) :
    D.reduce (fun i => sumValue (fun v => U v i) p) = φ (sumValue X p) := by
  induction p with
  | nil =>
    change D.reduce 0 = φ 0
    rw [map_zero,map_zero]
  | cons a p ih =>
    rcases a with ⟨z,w⟩
    have hz : IsAlgebraic ℚ z := hp (z,w) (List.mem_cons_self ..)
    have hp' : AlgebraicWords p := fun t h => hp t (List.mem_cons_of_mem _ h)
    change D.reduce (z • (fun i => wordValue (fun v => U v i) w : D.Rows) +
      (fun i => sumValue (fun v => U v i) p : D.Rows)) = φ (z • wordValue X w + sumValue X p)
    rw [map_add,map_add,ih hp',Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,
      word_lift hφ hu,hs z hz]
    rfl

end BoundaryDomains.RankRing
