import Theoretical.Inverse.RewardModel.FirstSlot
import Theoretical.Inverse.Forms.AmplifiedTables

/-! # Exact partitions and forbidden products survive amplification -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem amplify_nil (d k : ℕ) : amplify k (0 : Square d) = 0 := by
  apply slot_ext
  intro i
  rw [amplified_slot,Matrix.mul_zero,Matrix.zero_mul]

theorem amplify_total (k : ℕ) (s : Finset I) (f : I → Square d) :
    ∑ i ∈ s, amplify k (f i) = amplify k (∑ i ∈ s, f i) := by
  apply slot_ext
  intro j
  rw [Matrix.sum_mul,amplified_slot,Matrix.mul_sum]
  exact sum_congr rfl fun _ _ => amplified_slot _ _

theorem Perfect.multiple {f : Fin n → Square d} (h : Perfect G f) (k : ℕ) :
    Perfect G (fun i => amplify k (f i)) := by
  refine ⟨fun i => amplify_proj (h.proj i) _,?_,?_,?_⟩
  · intro j
    rw [amplify_total,h.complete,amplified_identity]
  · intro a ha
    rw [← amplify_mul,h.within a ha,amplify_nil]
  · intro a ha
    rw [← amplify_mul,h.across a ha,amplify_nil]

end BoundaryDomains.Payment
