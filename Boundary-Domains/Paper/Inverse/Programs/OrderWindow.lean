import Theoretical.Inverse.Programs.ProgramPrice
import Paper.Foundations.Resources.Queries
import Theoretical.Foundations.Tables.Amplification

/-! # Rescaling the order before taking either endpoint

The two comparisons do not have to use the same order multiplier.
Only the return estimate needs amplification of a graph table.
-/

noncomputable section
namespace BoundaryDomains.Program

variable {V J W : Type*} [Fintype J] [Fintype W]
  {L : J → Expr V} {E : W → W → Prop} {F : Coeff}
  {d k : ℕ} {Q K t z u ρ : ℝ}

theorem read_cost (hk : 0 < k) (hz : 0 ≤ z)
    (read : ∀ d, 0 < d → price F L d t ≤ Q - optimum F E (k*d) z)
    (hd : 0 < d) :
    price F L d t ≤ Q - optimum F E d z := by
  exact (read d hd).trans (sub_le_sub_left
    (optimum_multiple F E hz hd (Nat.mul_pos hk hd) (dvd_mul_left _ _)) _)

theorem read_bound (hk : 0 < k) (hz : 0 ≤ z)
    (read : ∀ d, 0 < d → price F L d t ≤ Q - optimum F E (k*d) z) :
    best F L t ≤ Q - envelope F E z := by
  rw [le_sub_comm]
  exact envelope_le hz fun _ hd _ hp => hp.le_optimum.trans
    (le_sub_comm.mp ((best_le F L t hd).trans (read_cost hk hz read hd)))

theorem build_bound (hk : 0 < k) (hz : 0 ≤ z)
    (build : ∀ d, 0 < d → Q - optimum F E (k*d) z ≤ price F L d t) :
    Q - envelope F E z ≤ best F L t := by
  apply le_best
  intro d hd
  exact (sub_le_sub_left (optimum_le_envelope F E (Nat.mul_pos hk hd) hz) Q).trans
    (build d hd)

theorem zero_reading (hk : 0 < k)
    (he : ∀ d, 0 < d → Q - optimum F E (k*d) 0 = price F L d 0) :
    Q - strict F E = best F L 0 := by
  exact le_antisymm (build_bound hk le_rfl fun d hd => (he d hd).le)
    (read_bound hk le_rfl fun d hd => (he d hd).ge)

theorem read_limiting (hk : 0 < k) (hK : 0 < K) (hρ : 0 < ρ)
    (read : ∀ z, 0 ≤ z → z ≤ ρ → ∀ d, 0 < d →
      price F L d (K*z) ≤ Q - optimum F E (k*d) z) :
    limiting F L ≤ Q - soft F E := by
  apply limiting_le
  intro t ht
  have hz := lt_min hρ (div_pos ht hK)
  have h := read_bound hk hz.le (read _ hz.le (min_le_left _ _))
  have hlt : K * min ρ (t / K) ≤ t := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  exact (best_antitone _ _ (mul_pos hK hz).le hlt).trans
    (h.trans (sub_le_sub_left (soft_le_envelope F E hz) Q))

theorem build_limiting (hk : 0 < k) (hK : 0 < K) (hρ : 0 < ρ)
    (build : ∀ z, 0 ≤ z → z ≤ ρ → ∀ d, 0 < d →
      Q - optimum F E (k*d) z ≤ price F L d (z/K)) :
    Q - soft F E ≤ limiting F L := by
  rw [sub_le_comm]
  apply le_soft
  intro t ht
  have hz := lt_min hρ ht
  have h := build_bound hk hz.le (build _ hz.le (min_le_left _ _))
  exact (sub_le_comm.mp (h.trans (best_le_limiting F L (div_pos hz hK)))).trans
    (envelope_mono _ _ hz.le (min_le_right _ _))

end BoundaryDomains.Program
