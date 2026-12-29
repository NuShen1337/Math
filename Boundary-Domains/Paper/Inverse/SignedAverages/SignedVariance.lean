import Paper.Inverse.SignedAverages.TraceCross
import Paper.Inverse.SignedAverages.SignConjugation

/-! # Exact normalized commutator average over all signed permutations -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program Finset Unitary
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem signed_variance [NeZero d] (A : Square d) :
    let I := Equiv.Perm (Fin d) × (Fin d → Bool)
    ∃ U : I → unitary (Square d),
      (∀ p, (U p).val = signMatrix p.2 *
        (1 : Square d).submatrix p.1 (Equiv.refl _)) ∧
      (∑ p, hsSquare (A*(U p).val - (U p).val*A)) / Fintype.card I =
        2*(hsSquare A - ‖mean A‖^2) := by
  obtain ⟨U,hU,he⟩ := signed_conjugation A
  refine ⟨U,hU,?_⟩
  let I := Equiv.Perm (Fin d) × (Fin d → Bool)
  have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  simp_rw [commutator_term]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,← Finset.mul_sum,
    ← Complex.re_sum,← trace_sum,← Matrix.mul_sum,he,scalar_cross]
  rw [div_eq_iff hn.ne',mul_div_assoc,mul_div_cancel_right₀ _ hd.ne']
  unfold I
  ring

end BoundaryDomains.Tracial
