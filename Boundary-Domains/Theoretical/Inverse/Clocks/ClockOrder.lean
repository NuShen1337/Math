import Statement.Inverse.Construction.ClockData
import Theoretical.Inverse.Clocks.ClockScalar
import Theoretical.Inverse.Spectra.SpectralOrder

/-! # Scalar envelopes for two matrices without a common eigenbasis -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem clock_bracket (hq : 0 < q) (hp : q ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    let b := stepSize p
    let A := (1-b) • R^q
    let B := b • R^p
    A ≤ reading p q R H ∧ reading p q R H ≤ A+B ∧
      A - (2*b) • R^p ≤ nextReading p q R H ∧ nextReading p q R H ≤ A-B := by
  let b := stepSize p
  have hb : 0 < b := (clock_constants hq hp).1
  obtain ⟨h₁,h₂⟩ := contraction_sandwich hr hr' hh hh' p
  have hlo : (1-b) • R^q ≤ reading p q R H :=
    le_add_of_nonneg_right (smul_nonneg hb.le h₁)
  have hhi : reading p q R H ≤ (1-b) • R^q + b • R^p :=
    add_le_add_right (smul_le_smul_of_nonneg_left h₂ hb.le) _
  refine ⟨hlo,hhi,sub_le_sub hlo le_rfl,?_⟩
  have h := sub_le_sub hhi (le_refl ((2*b) • R^p))
  have he : (1-b) • R^q + b • R^p - (2*b) • R^p = (1-b) • R^q - b • R^p := by
    rw [show (2:ℝ)*b = b+b by ring,add_smul,← sub_sub,add_sub_cancel_right]
  exact h.trans_eq he

theorem clock_positive (hq : 0 < q) (hp : q ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    0 ≤ nextReading p q R H ∧ nextReading p q R H ≤ reading p q R H ∧
      reading p q R H ≤ 1 := by
  let b := stepSize p
  have hb : 0 < b := (clock_constants hq hp).1
  have hu : b ≤ 1/32 := (clock_constants hq hp).2.1
  obtain ⟨_,hy,hf,_⟩ := clock_bracket hq hp hr hr' hh hh'
  have hpow := contraction_power hr hr' hp
  have hq₁ : R^q ≤ 1 := by simpa using (contraction_power hr hr' (Nat.zero_le q))
  have hn : 0 ≤ R^q := (hr.posSemidef.pow q).nonneg
  refine ⟨le_trans ?_ hf,sub_le_self _ (smul_nonneg (by positivity)
    (hr.posSemidef.pow p).nonneg),hy.trans ?_⟩
  · apply sub_nonneg.mpr
    exact (smul_le_smul_of_nonneg_left hpow (by positivity : 0 ≤ 2*b)).trans
      (smul_le_smul_of_nonneg_right (by linarith : 2*b ≤ 1-b) hn)
  · apply le_trans (add_le_add_right (smul_le_smul_of_nonneg_left hpow hb.le) _)
    rw [← add_smul,sub_add_cancel,one_smul]
    exact hq₁

theorem clock_profiles (hq : 0 < q) (hp : q ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) :
    let x := values hr.posSemidef.isHermitian
    let b := stepSize p
    let a := 1-b
    Monotone (fun i => a*x i ^ q) ∧
      Monotone (fun i => a*x i ^ q + b*x i ^ p) ∧
      Monotone (fun i => a*x i ^ q - (2*b)*x i ^ p) ∧
      Monotone (fun i => a*x i ^ q - b*x i ^ p) := by
  let b := stepSize p
  let x := values hr.posSemidef.isHermitian
  have hb : 0 < b := (clock_constants hq hp).1
  have hu : b ≤ 1/32 := (clock_constants hq hp).2.1
  have he : 2*b*p ≤ 1-b := (clock_constants hq hp).2.2
  have hx : Monotone x := values_mono _
  have hl (i) : 0 ≤ x i := (value_window hr hr' i).1
  have hh (i) : x i ≤ 1 := (value_window hr hr' i).2
  have hy : Monotone (fun i => (1-b)*x i ^ q) := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hx hij) q) (by linarith)
  refine ⟨hy,?_,?_,?_⟩
  · exact fun i j hij => add_le_add (hy hij)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl i) (hx hij) p) hb.le)
  · exact fun i j hij => clock_mono hq hp (by positivity) he (hl i) (hx hij) (hh j)
  · have h' : b*p ≤ 1-b := by nlinarith [mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) p)]
    exact fun i j hij => clock_mono hq hp hb.le h' (hl i) (hx hij) (hh j)

end BoundaryDomains.Clock
