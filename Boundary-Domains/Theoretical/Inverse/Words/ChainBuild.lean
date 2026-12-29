import Theoretical.Inverse.Words.ChainEstimate
import Theoretical.Inverse.Words.WordTerms

/-! # A chain lifts a complex tuple without changing order -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem chain_exact (w : Wrd V) (hx : Feasible .complex X) :
    ∃ Y : Table (chain w).Aux d, Feasible .complex Y ∧ (chain w).output X Y = wordValue X w ∧
      ∀ s : ℝ, 0 ≤ s → (chain w).charge X Y s = 0 := by
  induction w with
  | nil =>
    exact ⟨fun _ => 1,feasible_identity _ _,empty_output _ _,fun _ _ => rfl⟩
  | cons a w ih =>
    obtain ⟨Y,hy,hv,he⟩ := ih
    rw [chain]
    let A := wordValue X (a::w)
    have ha : Feasible .complex (fun _ : Unit => A) := fun _ =>
      ⟨word_mem _ hx,fun _ _ => trivial⟩
    refine ⟨place A Y,joined_feasible ha hy,head_output _ _ _ _ _,?_⟩
    intro s hs
    rw [head_charge,hv,he s hs,show A = _ from wordValue.eq_2 X a w,sub_self,
      badCount_zero (by simpa using hs)]

end BoundaryDomains.Short
