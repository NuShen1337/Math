import Theoretical.Inverse.CoupledSquares.OppositePair
import Theoretical.Inverse.CoupledSquares.SquareCount

/-! # Intra-square and inter-square comparisons of representative corners -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {T : Family r d}

theorem between (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ) (hne : i ≠ j)
    (a b : Answer) : ‖read T (corner i a)*read T (corner j b) -
        read T (corner j b)*read T (corner i a)‖ ≤ 4*δ := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨q,hq,hr⟩ := pair_link hl a b
    rw [← hq,← hr]
    exact read_commute h hs q
  · obtain ⟨q,hq,hr⟩ := pair_link hl b a
    rw [← hq,← hr,norm_sub_rev]
    exact read_commute h hs q

theorem side_pairs (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ)
    (i : Fin r) (s t : Bool) :
    ‖read T (corner i (false,s))*read T (corner i (true,t)) -
        read T (corner i (true,t))*read T (corner i (false,s))‖ ≤ 4*δ := by
  cases s <;> cases t
  · exact read_commute h hs (base i .r₁)
  · exact read_commute h hs (base i .c₁)
  · rw [norm_sub_rev]
    exact read_commute h hs (base i .c₂)
  · rw [norm_sub_rev]
    exact read_commute h hs (base i .r₂)

theorem diagonal_pairs (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ)
    (hz : 0 ≤ δ) (i : Fin r) (s : Bool) :
    ‖read T (corner i (s,false))*read T (corner i (s,true)) +
        read T (corner i (s,true))*read T (corner i (s,false))‖ ≤ 30*δ := by
  cases s
  · rw [add_comm]
    exact (square_anti h hs i).2
  · exact (square_anti h hs i).1.trans (by linarith)

set_option maxHeartbeats 600000 in
theorem same_square (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ)
    (hz : 0 ≤ δ) (i : Fin r) (a b : Answer) :
    ‖Pauli.residual (partner ((i,a.1),a.2) ((i,b.1),b.2))
      (read T (corner i a)) (read T (corner i b))‖ ≤ 30*δ := by
  rcases a with ⟨s,u⟩
  rcases b with ⟨t,w⟩
  by_cases he : s = t
  · subst t
    cases u <;> cases w <;> simp [Pauli.residual,partner,phase]
    · positivity
    · exact diagonal_pairs h hs hz i s
    · rw [add_comm]
      exact diagonal_pairs h hs hz i s
    · positivity
  have hl : 4*δ ≤ 30*δ := by linarith
  simp [Pauli.residual,partner,phase,he]
  cases s <;> cases t
  · exact (he rfl).elim
  · exact (side_pairs h hs i u w).trans hl
  · rw [norm_sub_rev]
    exact (side_pairs h hs i w u).trans hl
  · exact (he rfl).elim

end BoundaryDomains.Coupled
