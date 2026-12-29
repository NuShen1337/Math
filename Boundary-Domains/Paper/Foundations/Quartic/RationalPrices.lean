import Theoretical.Foundations.Quartic.FixedGaussian
import Paper.Foundations.GroupProgram.UnitPrice

/-! # Both short programs have rational and Gaussian rational price one -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

theorem expense_identity (a b : ℕ) (d : ℕ) :
    expense a b (1 : Table d) 1 1 (mainWord Order) 1 = d := by
  have hz : errorSum (1 : Table d) 1 1 = 0 := by simp [errorSum,mass,charge,gap]
  have hw : wordError (1 : Table d) 1 1 (mainWord Order) 1 = 0 := by
    rw [wordError,tail_zero,phase,constant_word,sub_self,rank_zero]
  rw [expense,hz,hw,mul_zero,mul_zero,zero_add,zero_add]
  simpa only [mul_zero,zero_add,sub_self,rank_zero] using identity_attains d 0

theorem assigned_identity (b n d : ℕ) (w : Text) :
    assignment b n w (1 : Table d) 1 1 1 = fun _ => 1 := by
  funext j
  rcases j with q | k | ⟨i,k⟩
  · simp [assignment,tableAt]
  · rw [assignment,one_pow]
  · rw [assignment,tailValue,constant_word]

theorem any_upper (F : Coeff) (a b : ℕ) (hd : 0 < d) :
    price F (mainTests a b) d 0 ≤ 1 := by
  have hh : Links (1 : Table d) 1 1 := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have hu (g : K) : ((1 : Table d) g).val ∈ unitary (Sq d) := (unitary _).one_mem
  have hx := assigned_price a b (show (mainWord Order).length = 718+2 from main_length _)
    hh rfl rfl rfl (fun g => ⟨hu g,hu g,hu g⟩) 1
  rw [assigned_identity,expense_identity] at hx
  refine (price_le _ _ (feasible_identity F d)).trans ?_
  rw [mainTests,hx,div_self (by positivity)]

theorem rational_price (hf : F = .rational ∨ F = .gaussian) (a b : ℕ) (hd : 0 < d) :
    price F (mainTests a b) d 0 = 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨X,hx,he⟩ := price_attained F (mainTests a b) d 0
  obtain ⟨hu,hf'⟩ := hx (.inr (.inl 0))
  have hz : (quartic (target X)).rank = d := full_quartic hf hu hf'
  have hl := recovery_loss a (show (mainWord Order).length = 718+2 from main_length _) hx
  have hp : d ≤ numerator (mainTests a b) 0 X :=
    hz.ge.trans ((Nat.le_add_left _ _).trans hl)
  refine (any_upper F a b hd).antisymm ?_
  rw [← he,le_div_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr hp

end BoundaryDomains.RootTable
