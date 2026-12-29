import Theoretical.Inverse.RectangularPins.FourEntries

/-! # Recovering all five source witnesses with disjoint letters -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem pin_from_map {W : Type} (a : PinKeys I J k l u → W) (f : W → R) :
    (pinFrom a).map f = pinFrom (f ∘ a) := by
  rfl

theorem pin_from_entries (p : Pin I J R k l u) : pinFrom p.entries = p := by
  rfl

theorem fill_pin [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    (F : FiniteFactor τ) {X : V → R} (hx : ∀ i, X i ∈ unitary R) (p : Pin I J R k l u) :
    ∃ (q : PinKeys I J k l u → ℚ) (Y : Augmented V (PinKeys I J k l u) → R),
      Y ∘ Sum.inl = X ∧ (∀ i, Y i ∈ unitary R) ∧
      (pinFrom (fourLetters V q)).map (ringValue (algebraMap ℂ R) Y) = p := by
  obtain ⟨q,Y,hY,hu,he⟩ := four_entries F hx p.entries
  refine ⟨q,Y,hY,hu,?_⟩
  rw [pin_from_map,show ringValue (algebraMap ℂ R) Y ∘ fourLetters V q = p.entries
    from funext he,pin_from_entries]

end BoundaryDomains.RankRing
