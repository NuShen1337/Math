import Theoretical.Foundations.TaggedGames.AnswerPadding
import Theoretical.Foundations.TaggedGames.BranchMass

/-! # The combined measurements and the oracular commutation rule -/

noncomputable section
namespace BoundaryDomains.Effective

open Finset Filter Topology
open scoped Classical ComplexOrder

open Saturation Reader Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {m n a b p q d e k : ℕ} {G : Arena m n} {A : Arena a p} {B : Arena b q}
  {t s : ℝ}

theorem TaggedTest.measurement (T : TaggedTest G A B) {M : Strategy a p d} {N : Strategy b q d}
    (hm : Measurement M) (hn : Measurement N) : Measurement (T.combine M N) := by
  constructor
  · intro x
    unfold combine
    cases T.tag x with
    | inl i => exact pad_clique (hm.clique i)
    | inr i => exact pad_clique (hn.clique i)
  intro x
  unfold combine
  cases T.tag x with
  | inl i => exact pad_total T.first_inv (hm.full i)
  | inr i => exact pad_total T.second_inv (hn.full i)

theorem TaggedTest.oracular (T : TaggedTest G A B) {M : Strategy a p d} {N : Strategy b q d}
    (hm : ∀ x y, (∃ u v, A.bad x y u v = true) → ∀ i j, Commute (M x i) (M y j))
    (hn : ∀ x y, (∃ u v, B.bad x y u v = true) → ∀ i j, Commute (N x i) (N y j)) :
    ∀ x y, (∃ u v, G.bad x y u v = true) → ∀ i j, Commute (T.combine M N x i) (T.combine M N y j) := by
  rintro x y ⟨u,v,hb⟩ i j
  have hr := T.rule x y
  unfold combine
  cases hx : T.tag x <;> cases hy : T.tag y <;> rw [hx,hy] at hr
  · rename_i l r
    exact pad_commute (hm l r (hr.2 ⟨u,v,hb⟩)) i j
  · exact absurd hb (by simp [hr u v])
  · exact absurd hb (by simp [hr u v])
  · rename_i l r
    exact pad_commute (hn l r (hr.2 ⟨u,v,hb⟩)) i j

end BoundaryDomains.Effective
