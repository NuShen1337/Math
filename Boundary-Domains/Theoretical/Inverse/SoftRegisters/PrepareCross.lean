import Theoretical.Inverse.SoftRegisters.Certification
import Theoretical.Inverse.FieldBalance.FieldCoordinates
import Theoretical.Inverse.SoftRegisters.ScaledCross
import Theoretical.Inverse.RewardModel.RepeatTable

/-! # Constructing all certificate slots after one fourfold amplification -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem Measurements.amplified {f : Fin n → Square d} (hf : Measurements G f) (k : ℕ) :
    Measurements G (fun i => amplify k (f i)) := by
  refine ⟨fun i => amplify_proj (hf.proj i) _,?_,?_⟩
  · intro j
    rw [amplify_total,hf.complete,amplified_identity]
  · intro a ha
    rw [← amplify_mul,hf.within a ha,amplify_nil]

theorem certified (hn : 0 < n) {f : Fin n → Square d} (hf : Measurements G f)
    (hF : ∀ i, Entries .rational (f i)) (ht : ∀ a ∈ G.cross, ‖f a.1*f a.2‖ < (tau n:ℝ)) :
    ∃ P Z V : Square (d*4*G.len), Registers .rational P Z V ∧
      G.ranks P Z V=0 ∧ P.rank=d*4 := by
  let _ : NeZero G.len := ⟨(G.len_pos hn).ne'⟩
  choose C Y hc hy he hx using fun a : G.cross =>
    gram_pair ((hF a.val.1).mul (hF a.val.2)) (ht a.val a.property)
  have hv (i) := Compiler.amplified_entries (hF i) 4
  refine checked_slots (hf.amplified 4) hv C Y hc hy he (fun a => ?_)
  rw [← amplify_mul]
  exact hx a

end BoundaryDomains.Payment
