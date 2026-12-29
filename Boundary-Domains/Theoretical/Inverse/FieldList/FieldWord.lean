import Theoretical.Inverse.FieldList.FieldAverage
import Theoretical.Inverse.Words.ChainTotal

/-! # Prefixes over the original coefficient field -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Factor
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d k : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem word_entries (w : Wrd V) (hx : Feasible F X) : Entries F (wordValue X w) := by
  induction w with
  | nil => exact Entries.one _
  | cons a w ih => exact (atom_entries hx (letter a)).mul ih

theorem chain_field (w : Wrd V) (hx : Feasible F X) :
    ∃ Y : Table (chain w).Aux d, Feasible F Y ∧ (chain w).output X Y = wordValue X w ∧
      ∀ s : ℝ, 0 ≤ s → (chain w).charge X Y s = 0 := by
  induction w with
  | nil =>
    exact ⟨fun _ => 1,feasible_identity _ _,empty_output _ _,fun _ _ => rfl⟩
  | cons a w ih =>
    obtain ⟨Y,hy,hv,he⟩ := ih
    rw [chain]
    let A := wordValue X (a::w)
    have ha : Feasible F (fun _ : Unit => A) := fun _ =>
      ⟨word_mem _ hx,word_entries _ hx⟩
    refine ⟨place A Y,joined_feasible ha hy,head_output _ _ _ _ _,?_⟩
    intro s hs
    rw [head_charge,hv,he s hs,show A = _ from wordValue.eq_2 X a w,sub_self,
      badCount_zero (by simpa using hs)]

variable [Fintype I] (S : I → Term V)

theorem chains_field [IndexOrder I] (hx : Feasible F X) :
    ∃ Y : Table (Bundle (chains S)) d, Feasible F Y ∧
      recorded S (joined X Y) = original S X ∧
      ∀ s : ℝ, 0 ≤ s → defects (aggregate (chains S)) s (joined X Y) = 0 := by
  choose Y hy hv he using fun i : I => chain_field (S i).2 hx
  refine ⟨together (P := chains S) Y,together_feasible hy,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [private_output]
    exact congrArg (fun M : Square d => ((S i).1:ℂ) • M) (hv i)
  · intro s hs
    rw [bundle_charge]
    exact Finset.sum_eq_zero fun i _ => he i s hs

end BoundaryDomains.Short
