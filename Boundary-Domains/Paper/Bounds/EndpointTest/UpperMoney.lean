import Theoretical.Bounds.EndpointTest.RankBound
import Paper.Bounds.EdgeCapacity.RealizeStrict
import Paper.Bounds.ColumnPlacement.ExactFill

/-! # Coordinate corners from packings of arbitrary score -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem match_score [Fintype V] (h : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (p : ℕ) (hd : 0 < d) {R : Table V d} (hr : Fits F G 0 R) :
    ∃ (s : ℕ) (P : Square s), Measured F G b k n t p P ∧ coordinate P ∧
      rankValue P = (1 - min 1 (score R / ((k : ℝ)/b))) / (t+2 : ℝ) := by
  obtain ⟨a,T,Z,hs,_,he,hz,hg⟩ := exact_fill hr hd hb hk
  rw [mask_rank] at he
  rw [← he]
  exact realize_strict h hk p hs hz T hg

theorem measured_nonempty [Fintype V] (h : Setup G b k n t) (hb : 0 < b)
    (hk : 0 < k) (F : Coeff) (p : ℕ) :
    ∃ (d : ℕ) (P : Square d), Measured F G b k n t p P ∧ coordinate P := by
  obtain ⟨d,P,ha,hc,_⟩ := match_score h hb hk p (by decide) (fits_zero F G 1 le_rfl)
  exact ⟨d,P,ha,hc⟩

theorem coord_upper [Fintype V] (h : Setup G b k n t) (hb : 0 < b) (hk : 0 < k)
    (hc : ∀ d (P : Square d), Measured F G b k n t p P → coordinate P → y ≤ rankValue P) :
    y ≤ benchmark F G b k t := by
  apply le_benchmark hb hk
  intro a ha R hr
  obtain ⟨d,P,hu,ht,he⟩ := match_score h hb hk p ha hr
  rw [← he]
  exact hc d P hu ht

end BoundaryDomains.Bounds.Capacity
