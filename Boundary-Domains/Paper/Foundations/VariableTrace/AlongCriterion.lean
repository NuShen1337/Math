import Theoretical.Foundations.VariableTrace.AlongAlgebra
import Paper.Inverse.TraceAlgebra.MeanTrace

/-! # Exactly the negligible families vanish in the quotient -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Program
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {ω : Filter ℕ} {A B : Family m}

theorem negligible_zero (m : ℕ → ℕ) (ω : Filter ℕ) : negligible ω (0 : Family m) := by
  change Tendsto (fun i => hsSquare (0 : Square (m i))) ω (𝓝 0)
  simp [hsSquare]
  exact tendsto_const_nhds

theorem negligible.add (ha : negligible ω A) (hb : negligible ω B) : negligible ω (A+B) := by
  unfold negligible at *
  have h := (ha.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => hs_nonneg _) fun i => hs_sum_le (A.val i) (B.val i)

theorem negligible.adjoint (ha : negligible ω A) : negligible ω (star A) := by
  change Tendsto (fun i => hsSquare (A.val i)ᴴ) ω (𝓝 0)
  simp_rw [hs_adj]
  exact ha

theorem negligible.left (ha : negligible ω A) (B : Family m) : negligible ω (B*A) := by
  obtain ⟨c,hc⟩ := B.property
  unfold negligible at *
  have h := ha.const_mul (c^2)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => hs_nonneg _) fun i => (hs_left (B.val i) (A.val i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (hs_nonneg _))

theorem negligible.right (ha : negligible ω A) (B : Family m) : negligible ω (A*B) := by
  simpa only [star_mul,star_star] using (ha.adjoint.left (star B)).adjoint

theorem ideal_iff (A : Family m) : A ∈ ideal m ω ↔ negligible ω A := by
  simp only [ideal,Submodule.mem_iInf]
  constructor
  · let I : Ideal (Family m) :=
      { carrier := {B | negligible ω B}
        zero_mem' := negligible_zero m ω
        add_mem' := fun ha hb => negligible.add ha hb
        smul_mem' := fun B _ ha => negligible.left ha B }
    exact fun h => h ⟨I,⟨fun B ha => negligible.right ha B⟩,fun _ ha => negligible.adjoint ha,
      fun _ ha => ha⟩
  · exact fun h I => I.property.2.2 A h

theorem quotient_eq (A B : Family m) : quotient ω A = quotient ω B ↔ negligible ω (A-B) := by
  rw [← ideal_iff]
  exact Ideal.Quotient.eq

theorem quotient_zero (A : Family m) : quotient ω A = 0 ↔ negligible ω A := by
  rw [← ideal_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem polynomial_zero {V : Type*} (X : V → Family m) (f : Expr V) :
    polynomial (fun v => quotient ω (X v)) f = 0 ↔
      Tendsto (fun i => hsSquare (eval (fun v => (X v).val i) f)) ω (𝓝 0) := by
  rw [polynomial_image,quotient_zero,negligible]
  simp_rw [polynomial_at]

end BoundaryDomains.Along
