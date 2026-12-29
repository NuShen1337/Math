import Paper.Foundations.VariableTrace.AlongLimit

/-! # Normalization, positivity and faithfulness without a dimension limit -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Program
open Tracial (mean)
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {m : ℕ → ℕ}

theorem square_limit (w : Ultrafilter ℕ) (A : Family m) :
    Tendsto (fun i => hsSquare (A.val i)) (w : Filter ℕ)
      (𝓝 (tau m w (star (quotient w A) * quotient w A)).re) := by
  rw [quotient_star,← map_mul]
  apply ((Complex.continuous_re.tendsto _).comp (tau_limit w (star A * A))).congr
  intro i
  change (mean ((A.val i)ᴴ * A.val i)).re = _
  rw [mean,← Complex.ofReal_natCast,Complex.div_ofReal_re,hsSquare]

theorem faithful (w : Ultrafilter ℕ) (X : Product m w) :
    (tau m w (star X * X)).re = 0 ↔ X = 0 := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [quotient_zero,negligible]
  exact ⟨fun h => by rw [← h]; exact square_limit w A,
    fun h => tendsto_nhds_unique (square_limit w A) h⟩

theorem positive (w : Ultrafilter ℕ) (X : Product m w) :
    0 ≤ tau m w (star X * X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  apply Complex.le_def.mpr
  refine ⟨ge_of_tendsto (square_limit w A) (Eventually.of_forall fun i => hs_nonneg _),?_⟩
  have h := congrArg Complex.im (tau_adjoint w (star (quotient w A) * quotient w A))
  rw [star_mul,star_star,Complex.star_def,Complex.conj_im] at h
  rw [Complex.zero_im]
  linarith

theorem tau_one (hd : ∀ i, 0 < m i) (w : Ultrafilter ℕ) : tau m w 1 = 1 := by
  rw [← map_one (quotient (m := m) (w : Filter ℕ))]
  apply tendsto_nhds_unique (tau_limit w _)
  apply tendsto_const_nhds.congr
  intro i
  change (1:ℂ) = mean (1 : Square (m i))
  rw [mean,trace_one,Fintype.card_fin,div_self (Nat.cast_ne_zero.mpr (hd i).ne')]

theorem nonzero (hd : ∀ i, 0 < m i) (w : Ultrafilter ℕ) : (1 : Product m w) ≠ 0 := by
  intro h
  have h₀ := tau_linear w 0 (1 : Product m w)
  rw [zero_smul,zero_mul] at h₀
  have h₁ := tau_one hd w
  rw [h,h₀] at h₁
  exact zero_ne_one h₁

theorem trace_properties (hd : ∀ i, 0 < m i) (w : Ultrafilter ℕ) :
    (1 : Product m w) ≠ 0 ∧ tau m w 1 = 1 ∧
      (∀ A : Family m, Tendsto (fun i => (A.val i).trace / m i)
        (w : Filter ℕ) (𝓝 (tau m w (quotient w A)))) ∧
      (∀ X Y, tau m w (X+Y) = tau m w X + tau m w Y) ∧
      (∀ z : ℂ, ∀ X, tau m w (z • X) = z * tau m w X) ∧
      (∀ X, tau m w (star X) = star (tau m w X)) ∧
      (∀ X Y, tau m w (X*Y) = tau m w (Y*X)) ∧
      (∀ X, 0 ≤ tau m w (star X * X)) ∧
      ∀ X, (tau m w (star X * X)).re = 0 ↔ X = 0 := by
  exact ⟨nonzero hd w,tau_one hd w,tau_limit w,tau_add w,tau_linear w,tau_adjoint w,
    tau_cyclic w,positive w,faithful w⟩

end BoundaryDomains.Along
