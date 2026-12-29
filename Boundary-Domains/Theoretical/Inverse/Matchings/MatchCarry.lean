import Theoretical.Inverse.Matchings.MatchRemainder
import Theoretical.Inverse.Matchings.MatchPair

/-! # Five projections with a prescribed rational sum -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open scoped Fin.CommRing

theorem balance_identity [NeZero n] {u : ℚ} (hu : ∃ k : ℤ, n*u = k) (p : Sites n) :
    balance (fun j : Fin n => remainder u (2*j.val+1)) p +
      balance (fun j : Fin n => -remainder u (2*j.val)) (stagger n p) + carry u p =
    2+u := by
  rcases p with ⟨i|i,j⟩
  · change 1+remainder u (2*j.val+1) + (1 + -remainder u (2*j.val)) +
      (u-(remainder u (2*j.val+1) - remainder u (2*j.val))) = _
    ring
  · change (1-remainder u (2*j.val+1)) + (1 - -remainder u (2*(j+1:Fin n).val)) +
      (u-(remainder u (2*j.val+1+1) - remainder u (2*j.val+1))) = _
    rw [remainder_cycle hu]
    ring

theorem five_sites [NeZero n] {u : ℚ} (hu : ∃ k : ℤ, n*u = k) (hl : 0 ≤ u)
    (hr : u ≤ 1) :
    ∃ Y : Fin 5 → SiteMatrix n, (∀ i, (Y i)ᵀ = Y i ∧ Y i * Y i = Y i) ∧
      ∑ i, Y i = (2+u) • (1 : SiteMatrix n) := by
  have hv (j : ℕ) : 0 ≤ remainder u j := Int.fract_nonneg _
  have hw (j : ℕ) : remainder u j < 1 := Int.fract_lt_one _
  obtain ⟨P,Q,hp,hp',hq,hq',he⟩ := paired_sites
    (fun j : Fin n => remainder u (2*j.val+1))
    (fun j => (neg_nonpos.mpr zero_le_one).trans (hv _)) (fun j => (hw _).le)
  obtain ⟨R,S,hr₁,hr₂,hs₁,hs₂,he'⟩ := staggered_sites
    (fun j : Fin n => -remainder u (2*j.val))
    (fun j => neg_le_neg (hw _).le)
    (fun j => (neg_nonpos.mpr (hv _)).trans zero_le_one)
  let D : SiteMatrix n := diagonal (carry u)
  have hd : Dᵀ = D ∧ D*D = D := by
    simp [D,diagonal_mul_diagonal,carry_idempotent hl hr]
  refine ⟨![P,Q,R,S,D],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hp,hp'⟩
    · exact ⟨hq,hq'⟩
    · exact ⟨hr₁,hr₂⟩
    · exact ⟨hs₁,hs₂⟩
    · exact hd
  rw [Fin.sum_univ_five]
  change P+Q+R+S+D = _
  rw [add_assoc (P+Q) R S,he,he',diagonal_add,show D = diagonal (carry u) from rfl,
    diagonal_add]
  simp_rw [balance_identity hu]
  ext i j
  by_cases h : i = j <;> simp [h]

end BoundaryDomains.Program
