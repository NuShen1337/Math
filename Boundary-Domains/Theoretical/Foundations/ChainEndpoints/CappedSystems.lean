import Theoretical.Foundations.Chains.Realization

/-! # Realization below a specified final system -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {ι : Type*} {R : Signs ι} {g : System ι}

theorem bounded_realizable_iff (hg : Local R g) (l : List (Word ι)) :
    (∃ u : Fin l.length → System ι, Monotone u ∧
      ∀ i, Local R (u i) ∧ Reads (u i) (l.get i) ∧ u i ≤ g) ↔
    l.Pairwise (Compatible R) ∧ ∀ i j, l.get i j = true → g j (l.get i) = true := by
  constructor
  · rintro ⟨u,hu,hs⟩
    refine ⟨(realizable_iff R l).mp ⟨u,hu,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩,?_⟩
    intro i j hj
    exact Bool.le_iff_imp.mp ((hs i).2.2 j (l.get i)) (((hs i).2.1 j).trans hj)
  rintro ⟨hp,hc⟩
  obtain ⟨u,hu,hs⟩ := (realizable_iff R l).mpr hp
  refine ⟨fun i => u i ⊓ g,fun i k h => inf_le_inf_right _ (hu h),fun i => ⟨?_,?_,inf_le_right⟩⟩
  · intro j x y hxy hx
    change u i j x ⊓ g j x = true at hx
    change u i j y ⊓ g j y = true
    have h1 := (hs i).1 j x y hxy (Bool.le_iff_imp.mp inf_le_left hx)
    have h2 := hg j x y hxy (Bool.le_iff_imp.mp inf_le_right hx)
    rw [h1,h2,inf_idem]
  intro j
  change u i j (l.get i) ⊓ g j (l.get i) = l.get i j
  rw [(hs i).2 j]
  exact inf_eq_left.mpr (Bool.le_iff_imp.mpr (hc i j))

end BoundaryDomains.Flips
