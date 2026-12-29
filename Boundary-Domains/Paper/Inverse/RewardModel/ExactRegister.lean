import Paper.Inverse.RewardModel.HardComplete
import Paper.Inverse.RewardModel.HardSound
import Theoretical.Inverse.RewardModel.NoReward

/-! # Payment for a false reward and all exact payment orders -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem reward (G : Game n q) (hn : 0 < n) (b : Bool)
    (sound : b = false → G.soundMatrix)
    (perfect : b = true → ∃ d : ℕ, 0 < d ∧ ∃ f : Fin n → Square d, Perfect G f) :
    (∀ (d : ℕ) (_ : 0 < d) (P Z V : Square d), Registers .complex P Z V →
      (P.rank:ℝ) ≤ (if b then (d:ℝ)/n else 0) + 2*G.failed P Z V) ∧
    (b = true → ∃ d : ℕ, 0 < d ∧ ∀ m, d ∣ m →
      ∃ P Z V : Square m, Registers .complex P Z V ∧ G.failed P Z V = 0 ∧ P.rank*n=m) ∧
    (∀ (F : Coeff) (d : ℕ), ∃ P Z V : Square d, Registers F P Z V ∧
      P.rank=0 ∧ G.failed P Z V = 0) := by
  refine ⟨fun _ hd _ _ _ h => hard_bound hn b sound hd h,?_,fun F d =>
    ⟨_,_,_,zero_registers F d,rank_zero,no_reward G d⟩⟩
  intro hb
  obtain ⟨d,hd,f,hf⟩ := perfect hb
  exact ⟨d*n,by positivity,perfect_orders hn hf⟩

end BoundaryDomains.Payment
