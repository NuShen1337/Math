import Statement.Inverse.RectangularPins.FourLetters
import Theoretical.Inverse.TraceNormalization.IntegerUnitary

/-! # Encoding finitely many arbitrary entries on the same unitary extension -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

omit [Algebra ℂ R] in
theorem four_are_unitary {X : V → R} {A B : K → R} (hx : ∀ i, X i ∈ unitary R)
    (ha : ∀ i, A i ∈ unitary R) (hb : ∀ i, B i ∈ unitary R) :
    ∀ i, assignFour X A B i ∈ unitary R := by
  rintro (i|⟨i,(_|_),(_|_)⟩)
  · exact hx i
  · exact ha i
  · exact ⟨by rw [assignFour,star_star]; exact (ha i).2,
      by rw [assignFour,star_star]; exact (ha i).1⟩
  · exact hb i
  · exact ⟨by rw [assignFour,star_star]; exact (hb i).2,
      by rw [assignFour,star_star]; exact (hb i).1⟩

theorem four_entries (F : FiniteFactor τ) {X : V → R} (hx : ∀ i, X i ∈ unitary R)
    (z : K → R) :
    ∃ (q : K → ℚ) (Y : Augmented V K → R),
      Y ∘ Sum.inl = X ∧ (∀ i, Y i ∈ unitary R) ∧
      ∀ a, ringValue (algebraMap ℂ R) Y (fourLetters V q a) = z a := by
  let inst := F.leftAlgebra
  let ord := F.actionOrder
  let so := F.actionStarOrdered
  choose q A B ha hb he using fun a => rational_unitaries (z a)
  refine ⟨q,assignFour X A B,rfl,four_are_unitary hx ha hb,fun a => ?_⟩
  rw [he a]
  simp [fourLetters,RankRing.difference,ringValue,assignFour,sub_eq_add_neg]

end BoundaryDomains.RankRing
