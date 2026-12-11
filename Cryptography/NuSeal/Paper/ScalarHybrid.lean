module

public import Statement.ScalarLWE
public import Paper.CCAUniform
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA MeasureTheory

private theorem rate_pos : 0 < rate := by unfold rate; positivity

/-- The normal residue masses partition the whole real line, including both tails. -/
theorem gaussian_normalized : (∀ z, 0 ≤ gaussianMass z) ∧ ∑ z, gaussianMass z = 1 := by
  let weight (x : ℝ) := Real.exp (-rate*x^2)
  let index (x : ℝ) : ZMod q := ((⌊x+1/2⌋ : ℤ) : ZMod q)
  have cell (z : ZMod q) : MeasurableSet {x : ℝ | index x = z} := by
    exact (MeasurableSet.of_discrete (s := {i : ℤ | (i : ZMod q) = z})).preimage
      (Int.measurable_floor.comp (measurable_id.add_const (1/2 : ℝ)))
  have iw : Integrable weight := integrable_exp_neg_mul_sq rate_pos
  have piece (z : ZMod q) : Integrable (fun x => if index x = z then weight x else 0) := by
    convert iw.indicator (cell z) using 1
    funext x; by_cases h : index x = z <;> simp [Set.indicator, h]
  have norm : 0 < Real.sqrt (Real.pi/rate) := Real.sqrt_pos.2 (div_pos Real.pi_pos rate_pos)
  constructor
  · intro z; apply div_nonneg _ norm.le
    exact integral_nonneg fun x => by split <;> positivity
  · unfold gaussianMass
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change (∑ z, ∫ x, if index x = z then weight x else 0) * _ = 1
    rw [← integral_finsetSum _ (fun z _ => piece z)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, weight, integral_gaussian]
    exact mul_inv_cancel₀ norm.ne'

/-- Even after reduction modulo q, the central rounded-normal cell outweighs a uniform residue. -/
theorem gaussian_central : 1/(q : ℝ) < gaussianMass 0 := by
  let S := Set.Icc (-(1/4):ℝ) (1/4)
  let weight (x : ℝ) := Real.exp (-rate*x^2)
  let g (x : ℝ) := if ((⌊x+1/2⌋ : ℤ) : ZMod q) = 0 then weight x else 0
  have floorMeas := Int.measurable_floor.comp (measurable_id.add_const (1/2 : ℝ))
  have cell : MeasurableSet {x : ℝ | ((⌊x+1/2⌋ : ℤ) : ZMod q) = 0} :=
    (MeasurableSet.of_discrete (s := {k : ℤ | (k : ZMod q) = 0})).preimage floorMeas
  have ig : Integrable g := by
    convert (integrable_exp_neg_mul_sq rate_pos).indicator cell using 1
    funext x; simp [g, weight, Set.indicator]
  have point (x : ℝ) : S.indicator (fun _ => (1/3:ℝ)) x ≤ g x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have ⟨lo, hi⟩ := hx
      have hf : ⌊x+1/2⌋ = (0:ℤ) := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [g, hf, Int.cast_zero, ite_true, weight]
      apply le_trans _ (Real.exp_le_exp.mpr (show -1 ≤ -rate*x^2 by
        have h1 : rate ≤ 1 := by norm_num [rate, sigma]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x), mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]))
      rw [Real.exp_neg]; simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos 1) Real.exp_one_lt_three.le
    · rw [Set.indicator_of_notMem hx]; dsimp [g,weight]; split <;> positivity
  have ic := (integrableOn_const (μ := volume) (s := S) (C := (1/3:ℝ)) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have integ := integral_mono ic ig point
  have lower : 1/6 ≤ ∫ x, g x := by
    convert integ using 1
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hn : 0 < Real.sqrt (Real.pi/rate) := Real.sqrt_pos.2 (div_pos Real.pi_pos rate_pos)
  have upper : Real.sqrt (Real.pi/rate) < 500000 := by
    apply (Real.sqrt_lt' (by norm_num)).2
    apply (div_lt_iff₀ rate_pos).2
    have := Real.pi_le_four
    norm_num [rate, sigma] at *; linarith
  change 1/(q : ℝ) < (∫ x, g x)/Real.sqrt (Real.pi/rate)
  apply (div_lt_div_iff₀ (by norm_num [q]) hn).2
  norm_num only [q, Nat.cast_ofNat, one_mul]
  linarith

theorem noise_normalized : (∀ e, 0 ≤ noiseMass e) ∧ ∑ e, noiseMass e = 1 := by
  constructor
  · exact fun e => Finset.prod_nonneg fun i _ => gaussian_normalized.1 (e i)
  · unfold noiseMass
    rw [← Fintype.prod_sum]
    simp [gaussian_normalized.2]

variable {A : Type} [Fintype A] [Nonempty A] {Q D : Nat}

theorem move_mean {B C E F : Type} [Fintype B] [Fintype C] [Fintype E] [Fintype F]
    (f : B → C → E → F → ℝ) :
    (mean fun b => mean fun c => mean fun e => mean (f b c e)) =
      mean fun t => mean fun b => mean fun c => mean fun e => f b c e t := by
  calc
    _ = mean fun b => mean fun c => mean fun t => mean fun e => f b c e t :=
      mean_congr fun b => mean_congr fun c => mean_comm (f b c)
    _ = mean fun b => mean fun t => mean fun c => mean fun e => f b c e t :=
      mean_congr fun _ => mean_comm _
    _ = _ := mean_comm _

theorem test_range (adv : Adversary A Q D) (pk : PublicKey) (y : Response) :
    0 ≤ lweTest adv pk y ∧ lweTest adv pk y ≤ 1 := by
  have range (b) : 0 ≤ testBranch adv b pk y ∧ testBranch adv b pk y ≤ 1 := by
    have bounds (s : Word bits) (d : Draw EncryptionTape bits bits (Out bits)) :
        0 ≤ ev (hit s) d ∧ ev (hit s) d ≤ 1 := by
      induction d with
      | ret r => exact ind_range _
      | row k ih | tag k ih | header k ih =>
        exact ⟨(mean_const 0).symm.le.trans (mean_mono fun u => (ih u).1),
          mean_le_const fun u => (ih u).2⟩
    have low {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
        0 ≤ mean f := (mean_const 0).symm.le.trans (mean_mono hf)
    constructor
    · exact low fun _ => low fun _ => low fun _ => low fun _ => (bounds _ _).1
    · exact mean_le_const fun _ => mean_le_const fun _ => mean_le_const fun _ => mean_le_const fun _ => (bounds _ _).2
  unfold lweTest; constructor <;> linarith [(range false).1, (range false).2, (range true).1, (range true).2]

theorem mean_div {I : Type} [Fintype I] (f : I → ℝ) (c : ℝ) :
    (mean fun i => f i / c) = mean f / c := by
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul]; ring

private theorem mean_translate {G : Type} [AddGroup G] [Fintype G] (a : G) (f : G → ℝ) :
    (mean fun y => f (y+a)) = mean f := mean_equiv (Equiv.addRight a) f

omit [Nonempty A] in
theorem uniform_fair (adv : Adversary A Q D) : lweUniform (lweTest adv) = 1/2 := by
  have hide (pk : PublicKey) (b : Bool) :
      (mean fun y : Response => testBranch adv b pk y) =
      mean fun a : A => mean fun s₀ : Word bits => mean fun s₁ : Word bits => mean fun y : Response =>
        mean fun u : GridTape => ev (hit s₀) (sim (encrypt pk) (gridCipher y u) (adv pk a) [] [] none) := by
    unfold testBranch; rw [← move_mean]
    refine mean_congr fun a => mean_congr fun s₀ => mean_congr fun s₁ => ?_
    exact mean_translate (offset (pick b s₀ s₁))
      (fun y => mean fun u : GridTape => ev (hit s₀) (sim (encrypt pk) (gridCipher y u) (adv pk a) [] [] none))
  unfold lweUniform lweTest
  trans mean (fun _ : PublicKey => (1/2 : ℝ))
  · apply mean_congr; intro pk
    have h : (mean fun y => testBranch adv false pk y) = mean fun y => testBranch adv true pk y :=
      (hide pk false).trans (hide pk true).symm
    rw [mean_div, mean_add, mean_sub, mean_const, h]; ring
  · exact mean_const _

end NuSeal.OriginalScalar
