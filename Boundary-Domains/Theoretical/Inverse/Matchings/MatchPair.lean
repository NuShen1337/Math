import Statement.Inverse.Shared.MatchData
import Theoretical.Inverse.Orders.Scalar

/-! # A pair of rational projections on each edge of a matching -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem paired_sites (r : Fin n → ℚ) (h : ∀ i, -1 ≤ r i) (h' : ∀ i, r i ≤ 1) :
    ∃ P Q : SiteMatrix n, Pᵀ = P ∧ P*P = P ∧ Qᵀ = Q ∧ Q*Q = Q ∧
      P + Q = diagonal (balance r) := by
  choose P Q hp hp' _hq hq hq' _ht he using fun i => rational_path_blocks (h i) (h' i)
  refine ⟨blockDiagonal P,blockDiagonal Q,?_,?_,?_,?_,?_⟩
  · simp only [blockDiagonal_transpose,hp]
  · simp only [← blockDiagonal_mul,hp']
  · simp only [blockDiagonal_transpose,hq]
  · simp only [← blockDiagonal_mul,hq']
  rw [← blockDiagonal_add]
  have hd : P + Q = fun i => diagonal (fun v : PairSite =>
      Sum.elim (fun _ => 1 + r i) (fun _ => 1 - r i) v) := by
    funext i
    rw [Pi.add_apply,he]
    have aux (c : ℚ) : c • (1 : Block ℚ 4 4) = diagonal fun _ => c := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [aux,aux,fromBlocks_diagonal]
  rw [hd,blockDiagonal_diagonal]
  rfl

theorem diagonal_sites (e : Equiv.Perm (Sites n)) (f : Sites n → ℚ) :
    reindexAlgEquiv ℚ ℚ e (diagonal f) = diagonal (fun p => f (e.symm p)) := by
  ext i j
  change diagonal f (e.symm i) (e.symm j) = _
  by_cases h : i = j
  · subst j; simp
  · simp [h]

theorem staggered_sites [NeZero n] (r : Fin n → ℚ)
    (h : ∀ i, -1 ≤ r i) (h' : ∀ i, r i ≤ 1) :
    ∃ P Q : SiteMatrix n, Pᵀ = P ∧ P*P = P ∧ Qᵀ = Q ∧ Q*Q = Q ∧
      P+Q = diagonal (fun p => balance r (stagger n p)) := by
  obtain ⟨P,Q,hp,hp',hq,hq',he⟩ := paired_sites r h h'
  let f := reindexAlgEquiv ℚ ℚ (stagger n).symm
  refine ⟨f P,f Q,?_,?_,?_,?_,?_⟩
  · rw [show (f P)ᵀ = f Pᵀ from rfl,hp]
  · rw [← map_mul,hp']
  · rw [show (f Q)ᵀ = f Qᵀ from rfl,hq]
  · rw [← map_mul,hq']
  · rw [← map_add,he]
    exact diagonal_sites _ _

end BoundaryDomains.Program
