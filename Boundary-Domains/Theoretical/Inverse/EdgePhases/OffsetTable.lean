import Theoretical.Inverse.EdgePhases.OffsetBounds
import Theoretical.Foundations.GroupWitness.RecordedWord
import Theoretical.Foundations.GroupProgram.TestCharge

/-! # The offset leaves all group multiplications exact -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

open Forms LocalRepair

variable {d n a b : ℕ} {T U V : RootTable.Table d} {Z : Square d} {β : ℝ} {w : Text}

theorem shifted_feasible (b n : ℕ) (w : Text) (β : ℝ)
    (hu : ∀ g, (T g).val ∈ unitary (Square d) ∧
      (U g).val ∈ unitary (Square d) ∧ (V g).val ∈ unitary (Square d))
    (hz : Z ∈ unitary (Square d)) : Feasible .complex (shifted b n w T U V Z β) := by
  intro i
  refine ⟨?_,fun _ _ => trivial⟩
  rcases i with l | i | ⟨_,k⟩
  · exact table_unitary hu l.val.1 l.val.2
  · exact (unitary _).pow_mem hz (i.val+1)
  · exact unitary_smul (circle_unit _) (tail_unitary hu w (k.val+1))

theorem shifted_entry (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (i : Fin 3) (g : K) : entry (shifted b n w T U V Z β) i g = (tableAt T U V i g).val := by
  refine Eq.trans ?_ (table_entry (b := b) (n := n) (w := w) (Z := Z) h hT hU hV i g)
  unfold entry item
  split <;> rfl

theorem shifted_letter (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (hu : ∀ g, (T g).val ∈ unitary (Square d) ∧
      (U g).val ∈ unitary (Square d) ∧ (V g).val ∈ unitary (Square d)) (s : Symbol Order) :
    (nameRoot b n s).read (shifted b n w T U V Z β) =
      (evaluate (readRoots T U V) s).val := by
  apply phase_label (shifted_entry h hT hU hV)
  intro i g
  rw [shifted_entry h hT hU hV]
  exact unitary_inverse (table_unitary hu _ _)

theorem shifted_group (h : Links T U V) (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    (he : errorSum T U V = 0) (i : Fin 3) (g l : K) :
    eval (shifted b n w T U V Z β) (prodTest b n i g l).term = 0 := by
  have hh : tableBill (shifted b n w T U V Z β) = 0 :=
    (multiplication_bill (shifted_entry h hT hU hV)).trans he
  simp only [tableBill,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,forall_const] at hh
  have hr : Module.finrank ℂ (LinearMap.range (Matrix.toLin'
      (eval (shifted b n w T U V Z β) (prodTest b n i g l).term))) = 0 := hh i g l
  have hn := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  exact Matrix.toLin'.injective (hn.trans (map_zero _).symm)

end BoundaryDomains.Phase
