import Theoretical.Foundations.FiberWindow.FoldLimit
import Theoretical.Foundations.Alternation.ReindexGame

/-! # Independent sets in a join and preservation under relabeling -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

theorem independent_side [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    m ≤ (graphJoin G (⊥ : SimpleGraph (Fin m))).indepNum := by
  let S := univ.image (Sum.inr : Fin m → V ⊕ Fin m)
  have hs : (graphJoin G (⊥ : SimpleGraph (Fin m))).IsIndepSet S := by
    intro u hu v hv _ he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    exact join_right.mp he
  have hh := hs.card_le_indepNum
  rwa [show S.card = m by
    unfold S
    rw [card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]] at hh

variable [Fintype V] [Fintype W]

theorem strict_fold_le (f : Gᶜ →g Hᶜ) (F : Coeff) : strict F G.Adj ≤ strict F H.Adj := by
  refine envelope_le le_rfl ?_
  intro d hd P hp
  have he : score (foldTable f P) = score P := by rw [score,push_rank f hp,score]
  exact he.symm.le.trans ((push_fits f hp).le_envelope hd)

theorem label_values (G : SimpleGraph V) :
    (labelGraph G).indepNum = G.indepNum ∧ ∀ F,
      strict F (labelGraph G).Adj = strict F G.Adj ∧
      soft F (labelGraph G).Adj = soft F G.Adj := by
  obtain ⟨f,g,_⟩ := by_number G
  exact ⟨(three_parameters g f).1,fun F =>
    ⟨le_antisymm (strict_fold_le g F) (strict_fold_le f F),
     le_antisymm (soft_fold_le g F) (soft_fold_le f F)⟩⟩

end BoundaryDomains.Flips
