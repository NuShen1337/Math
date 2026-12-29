import Theoretical.Foundations.Saturation.PartitionMass
import Theoretical.Foundations.Costs.OptimalCut

/-! # Rank equals rejected mass on commuting tested pairs -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem reject_nonneg (hp : IsProjection P) (hq : IsProjection Q) :
    0 ≤ (P*Q).trace.re := by
  have h := badCount_trace (P*Q) 0
  rw [conjTranspose_mul,hp.hermitian,hq.hermitian,Matrix.mul_assoc,
    ← Matrix.mul_assoc P,hp.idem,trace_mul_comm,Matrix.mul_assoc,hq.idem] at h
  simpa using h

theorem joint_projection (hp : IsProjection P) (hq : IsProjection Q) (hc : Commute P Q) :
    IsProjection (P*Q) := by
  constructor
  · rw [conjTranspose_mul,hp.hermitian,hq.hermitian,hc.eq]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,← hc.eq,Matrix.mul_assoc P Q Q,
      hq.idem,← Matrix.mul_assoc,hp.idem]

theorem per_reject (hM : Measurement M) (hc : G.compatible M)
    (ht : ∀ x y, 0 < G.weight x y → t ≤ (G.weight x y:ℝ))
    (x y : Fin m) (a b : Fin n) :
    t * (if G.rejects x y a b then ((M x a*M y b).rank : ℝ) else 0) ≤
      (G.weight x y:ℝ) * G.cost M x y a b := by
  have hp := (hM.clique x).proj a
  have hq := (hM.clique y).proj b
  split
  · rename_i hb
    have hr := (joint_projection hp hq (hc _ _ _ _ hb)).trace_eq_rank
    simp only [Arena.cost,hb.2,↓reduceIte,hr,Complex.natCast_re]
    exact mul_le_mul_of_nonneg_right (ht x y hb.1) (Nat.cast_nonneg _)
  · rw [mul_zero]
    apply mul_nonneg (G.weight_nonneg x y)
    rw [Arena.cost]
    split
    · exact reject_nonneg hp hq
    · exact le_rfl

end BoundaryDomains.Saturation
