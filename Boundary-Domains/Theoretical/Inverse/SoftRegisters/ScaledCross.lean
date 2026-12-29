import Theoretical.Inverse.SoftRegisters.RealBlock
import Theoretical.Inverse.Division.Slot

/-! # The same four copies simultaneously supply a certificate and its complement -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

open Factor

theorem gram_pair (ha : Entries .rational A) (hn : ‖A‖ < (tau n:ℝ)) :
    ∃ X Y : Square (d*4), Entries .rational X ∧ Entries .rational Y ∧
      Xᴴ*X+Yᴴ*Y=1 ∧ errorPair (tau n) 1 X (amplify 4 A)=0 := by
  let M : Square d := (tau n:ℝ)^2 • (1:Square d) - Aᴴ*A
  have ht : (tau n:ℝ)^2 < 1 := by
    obtain ⟨h₀,h₁⟩ := tau_bounds n
    have hv : (tau n:ℝ) ≤ 1/4 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁
    nlinarith [show 0 < (tau n:ℝ) by exact_mod_cast h₀]
  have hm : Entries .rational M := gram_entries ha _
  have h₀ := full_form (gram_gap A hn) hm
  have h₁ := full_form (gram_other A ht) ((Entries.one _).sub hm)
  simp only [copies] at h₀ h₁
  obtain ⟨X,hX,_,hx⟩ := h₀
  obtain ⟨Y,hY,_,hy⟩ := h₁
  refine ⟨X,Y,hX,hY,?_,?_⟩
  · erw [hx,hy,repeat_eq,repeat_eq,← map_add,add_sub_cancel,amplified_identity]
  · erw [errorPair,hx,repeat_eq,map_sub,map_smul,amplified_identity,amplify_mul,amplify_star,
      sub_add_cancel]
    rw [← Complex.coe_smul,Complex.ofReal_pow,sub_self]

end BoundaryDomains.Payment
