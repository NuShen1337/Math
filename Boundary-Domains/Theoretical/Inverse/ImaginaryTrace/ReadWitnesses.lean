import Theoretical.Inverse.ImaginaryTrace.ReadWords

/-! # A single large projection and one choice of conjugation for the entire rational diagram -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem read_witnesses (j : ι) {X : ι → D.Space} (hx : ∀ a, X a ∈ unitary D.Space)
    (hs : X j * X j = -1) (hc : ∀ a, Commute (X j) (X a)) :
    ∃ (F : FrameChoice D) (bar : Bool) (Z : ι → F.target.Space),
      (∀ a, Commute (D.reduce F.projection) (X a)) ∧
      X j * D.reduce F.projection =
        (if bar then -Complex.I else Complex.I) • D.reduce F.projection ∧
      (∀ a, Z a ∈ unitary F.target.Space) ∧ Z j = algebraMap ℂ F.target.Space Complex.I ∧
      ∀ (f : Expr ι) A, D.reduce A = ringValue (scalars D) X f →
        F.target.reduce (F.oriented bar A) = ringValue (scalars F.target) Z f := by
  obtain ⟨F,hf,hg⟩ := choose_orientation (hx j) hs
  choose U hu using fun i => reduce_onto D (X i)
  let Y := fun i => F.target.reduce (F.read (U i))
  have hv (i : ι) : Commute (D.reduce F.projection) (D.reduce (U i)) := by
    rw [hu]
    exact hg _ (hc i)
  have hy (i : ι) : Y i ∈ unitary F.target.Space :=
    read_unit F (U i) (by rw [hu]; exact hx i) (hv i)
  have he (f : Expr ι) (A : D.Rows) (ha : D.reduce A = ringValue (scalars D) X f) :
      F.target.reduce (F.read A) = ringValue (scalars F.target) Y f := by
    apply Eq.trans _ (read_words F U hv f).2
    apply F.read_eq
    have hr : PreservesStar D.reduce := fun B => (reduce_star D B).symm
    rw [polynomial_map _ (scalars D) _ hr,funext hu,ha]
  rcases hf with hp|hn
  · exact ⟨F,false,Y,fun i => hg _ (hc i),hp,hy,
      F.read_scalar (U j) _ (by rw [hu,hp]),he⟩
  obtain ⟨σ,hσ,hc',hz⟩ := conjugation_map F.target
  refine ⟨F,true,fun i => σ (Y i),fun i => hg _ (hc i),hn,
    fun i => unitary_map σ hσ (hy i),?_,?_⟩
  · change σ (F.target.reduce (F.read (U j))) = _
    rw [F.read_scalar (U j) (-Complex.I) (by rw [hu,hn]),hz,star_neg,
      Complex.star_def,Complex.conj_I,neg_neg]
  · intro f A ha
    change F.target.reduce (conjugateRows (F.read A)) = _
    rw [← hc',he f A ha,polynomial_map _ (scalars F.target) _ hσ]

end BoundaryDomains.Moment
