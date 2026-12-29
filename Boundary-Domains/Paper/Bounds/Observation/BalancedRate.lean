import Paper.Bounds.Observation.CostCap

/-! # Constant observations for balanced starts, including nonminimal ambient spaces -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral
open Filter Topology

variable [Fintype V] {T : ℝ}

theorem balanced_velocity (hp : ∀ i, IsProjection (P i))
    (he : ∀ i, mass P*P i = s • P i) : velocity P = 0 := by
  funext i
  have hm : P i*mass P = s • P i := by
    have h := congrArg Matrix.conjTranspose (he i)
    rwa [conjTranspose_mul,(hp i).hermitian,mass_star (fun j => (hp j).hermitian),
      conjTranspose_smul,star_trivial,(hp i).hermitian] at h
  rw [velocity,he,hm,Matrix.smul_mul,(hp i).idem,← two_smul ℝ,sub_self,smul_zero]
  rfl

theorem balanced_value (hp : ∀ i, IsProjection (P i)) (hg : 0 < totalRank P)
    (he : ∀ i, mass P*P i = s • P i) : value P P = s := by
  have hv : mass P*mass P = s • mass P := by
    change mass P*(∑ i, P i) = s • ∑ i, P i
    rw [Finset.mul_sum,Finset.smul_sum]
    exact sum_congr rfl fun i _ => he i
  rw [value,hv,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,trace_mass hp]
  field_simp

theorem balanced_rate [Nonempty V] (hp : Fits .complex E 0 P) (hd : 0 < d)
    (hg : 0 < totalRank P) (hs : score P = s) (he : ∀ i, mass P*P i = s • P i)
    (ht : 1 ≤ T) : s ≤ corrected E T := by
  have hc : IsPath P (fun _ => P) := by
    refine ⟨rfl,fun t _ => ?_⟩
    rw [balanced_velocity hp.proj he]
    exact hasDerivAt_const t P
  let u : Run E := ⟨d,P,fun _ => P,hd,hg,hp,hc,fun _ _ => hp.proj,fun _ _ _ => rfl⟩
  obtain ⟨v,_,_,hv,ha⟩ := span_run u
  have ht' : 0 < T := by linarith
  have hl : s ≤ score v.initial := hs.ge.trans hv
  have hh : average v.initial v.path T = s := by
    have hf : (∫ t in (0:ℝ)..T, value v.initial (v.path t)) = ∫ _t in (0:ℝ)..T, s := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht'.le]
      exact fun t ht => (ha t ht.1).trans (balanced_value hp.proj hg he)
    rw [average,hf,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp
  have hz := v.decay ht
  rw [hh,Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (sub_nonpos.mpr hl)),mul_zero,zero_div] at hz
  have h0 : v.penalty T = 0 := le_antisymm hz (v.penalty_nonneg ht'.le)
  have h := v.lower ht'.le
  rw [h0,mul_zero,sub_zero] at h
  exact hl.trans h

end BoundaryDomains.Bounds.Budget
