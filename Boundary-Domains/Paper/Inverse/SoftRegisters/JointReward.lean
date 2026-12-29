import Paper.Inverse.SoftRegisters.RationalReward
import Theoretical.Inverse.SoftRegisters.SoftLower
import Theoretical.Inverse.SoftRegisters.SoftOff
import Theoretical.Inverse.RewardModel.NoReward

/-! # Rational positive payment and the universal rank bound -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem rational_reward (G : Game n q) (hn : 0 < n) (b : Bool)
    (sound : b = false → G.soundMatrix)
    (perfect : b = true → ∃ d : ℕ, 0 < d ∧ ∃ f : Fin n → Square d, Perfect G f) :
    (∀ (d : ℕ) (_ : 0 < d) (P Z V : Square d), Registers .complex P Z V →
      (P.rank:ℝ) ≤ (if b then (d:ℝ)/G.len else 0) + 4*G.ranks P Z V) ∧
    (b = true → ∃ d : ℕ, 0 < d ∧ ∀ m, d ∣ m →
      ∃ P Z V : Square m, Registers .rational P Z V ∧ G.ranks P Z V = 0 ∧ P.rank*G.len=m) ∧
    (∀ d : ℕ, ∃ P Z V : Square d, Registers .rational P Z V ∧
      P.rank=0 ∧ G.ranks P Z V = 0) := by
  refine ⟨fun _ hd _ _ _ h => soft_register_bound hn b sound hd h,?_,fun d =>
    ⟨_,_,_,zero_registers .rational d,rank_zero,no_soft_reward G d⟩⟩
  intro hb
  obtain ⟨d,hd,f,hf⟩ := perfect hb
  have hv := G.len_pos hn
  exact ⟨(d+d)*4*G.len,by positivity,rational_payment hn hf⟩

end BoundaryDomains.Payment
