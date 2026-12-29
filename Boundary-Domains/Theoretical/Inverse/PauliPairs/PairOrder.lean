import Theoretical.Inverse.PauliPairs.SpinWords
import Theoretical.Inverse.PauliPairs.Counting
import Theoretical.Inverse.SignRepair.SignInduction

/-! # A dimension obstruction from approximate pairs of involutions -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

theorem approximate_divisibility [Fintype V] [NeZero d] {X : Table (V × Bool) d}
    (h : Approx partner δ X) (hz : 0 ≤ δ) (ht : 2*δ ≤ 1)
    (he : 16*Fintype.card V*δ ≤ 1) : 2^Fintype.card V ∣ d := by
  have hl : 8*(univ : Finset (V × Bool)).card*δ ≤ 1 := by
    rw [card_univ,Fintype.card_prod,Fintype.card_bool]
    push_cast
    linarith
  obtain ⟨Y,hY,hf,_⟩ := repair_subset partner_symmetric partner_self h hz ht univ hl
  exact divides_order hY.signs (fun i => hf i (mem_univ i))

theorem squared_divisibility [NeZero d] {X : Table ((Fin r × Bool) × Bool) d}
    (hr : 0 < r) (hz : 0 ≤ z) (ht : (r:ℝ)^2*z ≤ 1/1000000)
    (h : Approx partner (30000*z) X) : 4^r ∣ d := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ha : (r:ℝ)*z ≤ 1/1000000 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (r:ℝ) ≤ r^2) hz).trans ht
  have hb : z ≤ 1/1000000 := (le_mul_of_one_le_left hz hr').trans ha
  have he : 16*(Fintype.card (Fin r × Bool):ℝ)*(30000*z) ≤ 1 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    linarith
  have hd := approximate_divisibility h (by positivity) (by linarith) he
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm, pow_mul] at hd
  exact hd

end BoundaryDomains.Pauli
