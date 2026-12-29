import Theoretical.Bounds.Placement.CompleteGram
import Theoretical.Bounds.Placement.CapitalFrame

/-! # A coordinate compression for a prescribed kernel defect -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem place_coordinate [Fintype J] {S : ProductList L J} {X : Table L s}
    (hx : Action F S X) (T : Finset (Fin s)) (he : bill S X = (16 : ℂ) • gapBlock k T)
    (hk : 0 < k) (ht : Fintype.card J = r^2) (hr : 16*k+5 < r)
    (e : Stage J × Fin s ≃ Fin d) :
    ∃ Z : Stage J → Block ℂ d s, Box F Z ∧
      coordinate (flat (r^2) (leftCol S Z X)) ∧
      Entries .rational (flat (r^2+1) (rightCol S Z X)) ∧
      coordinate (compress (r^2) k (flat (r^2) (leftCol S Z X))
        (flat (r^2+1) (rightCol S Z X))) := by
  have h7 : Fintype.card (Fin 7) ≤ Fintype.card (Stage J) := by
    simp only [Fintype.card_fin,Stage,Fintype.card_option,ht]
    nlinarith
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le h7
  obtain ⟨B,fb,hb,hg⟩ := rational_pair e a hr T
  have hz := tag_box e F
  obtain ⟨W,hw,hu,hv⟩ := match_columns hz hx (tag_scale e (a 0) r F) (rational_entries fb F)
    (by rw [ht];exact scaled_gram (hz.iso _) _) (by rwa [ht]) (hg.trans he.symm)
  refine ⟨W,hw,?_,?_,?_⟩
  · rw [hu];exact first_coordinate e _ (by omega)
  · rw [hv];exact flat_field fb _
  · rw [hu,hv];exact placed_gap e _ (by omega) hk T hg

end BoundaryDomains.Bounds.Capacity
