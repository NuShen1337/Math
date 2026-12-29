import Paper.Bounds.EdgeCorrection.CorrectionTrace
import Paper.Bounds.EdgeCorrection.EdgePairLaw
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Counting each undirected edge once -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem edge_number_eq (G : SimpleGraph V) : edgeNumber G.Adj = G.edgeFinset.card := by
  have he (u : V) : degree G.Adj u = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    unfold degree
    congr 1
    ext v
    simp
  rw [edgeNumber,← Nat.cast_sum]
  simp only [he,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem oriented_sum (e : (Σ v, Fin (r v)) ≃ Fin n) (hs : ∀ u v, E u v → E v u)
    (hh : H.IsHermitian) :
    (2:ℝ) • blockAddition E e H =
      ∑ u, ∑ v, if E u v then edgeAddition (cell e u*H*cell e v) else 0 := by
  let f := fun u v => if E u v then rowRoot (cell e u*H*cell e v) - cell e u*H*cell e v else 0
  have he : blockAddition E e H = ∑ u, ∑ v, f u v := by
    rw [blockAddition,rootSum,masked,← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : E u v <;> simp [f,h]
  rw [he,two_smul]
  nth_rw 2 [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases huv : E u v
  · simp only [f,huv,hs u v huv,ite_true,edgeAddition,conjTranspose_mul,
      (cell_projection e u).hermitian,(cell_projection e v).hermitian,hh.eq,← Matrix.mul_assoc]
    abel
  · have hvu : ¬ E v u := fun h => huv (hs v u h)
    simp [f,huv,hvu]

end BoundaryDomains.Bounds.Spectral
