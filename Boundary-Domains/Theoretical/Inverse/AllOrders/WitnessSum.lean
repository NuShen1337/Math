import Statement.Inverse.AllOrders.ResidueData
import Theoretical.Inverse.Orders.BlockPrograms

/-! # Direct sums preserve every norm constraint in a program -/

noncomputable section
namespace BoundaryDomains.Phase

open Finset Filter Topology Real RootTable Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n a B k d : ℕ} {D : Set ℕ} {t : ℝ}

variable {V J : Type} {F : Coeff} {L : J → Expr V}

theorem zero_order (F : Coeff) (L : J → Expr V) (ht : 0 ≤ t) :
    0 ∈ zeroOrders F L t := by
  refine ⟨fun _ => 1,feasible_identity _ _,fun j => ?_⟩
  have h : eval (fun _ : V => (1 : Square 0)) (L j) = 0 := Subsingleton.elim _ _
  rw [h,norm_zero]
  exact ht

theorem orders_add (hm : m ∈ zeroOrders F L t) (hn : n ∈ zeroOrders F L t) :
    m+n ∈ zeroOrders F L t := by
  obtain ⟨X,hX,he⟩ := hm
  obtain ⟨Y,hY,hf⟩ := hn
  refine ⟨_,hX.pair hY,fun j => ?_⟩
  rw [pair_eval]
  exact (NonUnitalStarAlgHom.norm_apply_le diagonalPair _).trans (max_le (he j) (hf j))

end BoundaryDomains.Phase
