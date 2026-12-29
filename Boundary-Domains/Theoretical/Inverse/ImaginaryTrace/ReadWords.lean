import Theoretical.Inverse.ScalarOrientation.OrientedCorner
import Theoretical.Inverse.Transfer.EvaluateRank

/-! # Rational evaluation commutes with compression by a projection central on the tuple -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem frame_star (F : FrameChoice D) :
    star (D.reduce F.projection) = D.reduce F.projection := by
  rw [reduce_star]
  apply congrArg D.reduce
  funext i
  simp [FrameChoice.projection,star_eq_conjTranspose]

theorem read_unit (F : FrameChoice D) (A : D.Rows) (ha : D.reduce A ∈ unitary D.Space)
    (hc : Commute (D.reduce F.projection) (D.reduce A)) :
    F.target.reduce (F.read A) ∈ unitary F.target.Space := by
  have hs : Commute (D.reduce F.projection) (D.reduce (star A)) := by
    rw [← reduce_star,← commute_star_comm,frame_star]
    exact hc
  constructor
  · rw [reduce_star,← F.read_star,← F.read_mul _ _ hc,← map_one F.target.reduce,
      ← F.read_one]
    apply F.read_eq
    rw [map_mul,← reduce_star,map_one,ha.1]
  · rw [reduce_star,← F.read_star,← F.read_mul _ _ hs,← map_one F.target.reduce,
      ← F.read_one]
    apply F.read_eq
    rw [map_mul,← reduce_star,map_one,ha.2]

theorem read_words (F : FrameChoice D) (U : ι → D.Rows)
    (hc : ∀ j, Commute (D.reduce F.projection) (D.reduce (U j))) (f : Expr ι) :
    Commute (D.reduce F.projection) (D.reduce (ringValue (algebraMap ℂ D.Rows) U f)) ∧
      F.target.reduce (F.read (ringValue (algebraMap ℂ D.Rows) U f)) =
        ringValue (scalars F.target) (fun j => F.target.reduce (F.read (U j))) f := by
  induction f with
  | var i => exact ⟨hc i,rfl⟩
  | const q =>
    rw [ringValue,ringValue]
    refine ⟨(show Commute (algebraMap ℂ D.Space (q:ℂ)) _ from Algebra.commutes _ _).symm,?_⟩
    exact F.read_scalar _ _ (by rw [Algebra.smul_def]; rfl)
  | add f g hf hg =>
    rw [ringValue,ringValue,map_add,F.read_add,map_add,hf.2,hg.2]
    exact ⟨hf.1.add_right hg.1,rfl⟩
  | mul f g hf hg =>
    rw [ringValue,ringValue,map_mul,F.read_mul _ _ hg.1,hf.2,hg.2]
    exact ⟨hf.1.mul_right hg.1,rfl⟩
  | adj f hf =>
    rw [ringValue,ringValue,← reduce_star,F.read_star,← reduce_star,hf.2,
      ← commute_star_comm,frame_star]
    exact ⟨hf.1,rfl⟩

end BoundaryDomains.Moment
