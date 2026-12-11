module

public import Paper.RoundedNormal
public import Paper.ScalarTail

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA MeasureTheory Real

abbrev errorLimit : ℕ := 47*sigma
abbrev errorCuts := Fin (2*errorLimit)
def cutIndex (i : errorCuts) : ℤ := (i.val:ℤ)-errorLimit
noncomputable def step (k : ℤ) (x : ℝ) : ℝ := if ⌊x+1/2⌋ ≤ k then 1 else 0
noncomputable def errorCDF (k : ℤ) : ℝ :=
  (∫ x : ℝ, density x * step k x)/normalScale

theorem step_integrable (k : ℤ) : Integrable (fun x : ℝ => density x * step k x) := by
  have h : MeasurableSet {x : ℝ | ⌊x+1/2⌋ ≤ k} :=
    (MeasurableSet.of_discrete (s := {i : ℤ | i ≤ k})).preimage
      (Int.measurable_floor.comp (measurable_id.add_const (1/2:ℝ)))
  convert (integrable_exp_neg_mul_sq positive_rate).indicator h using 1
  funext x; simp [step,Set.indicator,density,mul_ite]

theorem errorCDF_range (k : ℤ) : 0 ≤ errorCDF k ∧ errorCDF k ≤ 1 := by
  unfold errorCDF
  constructor
  · apply div_nonneg _ scale_pos.le
    apply integral_nonneg; intro x; dsimp only [step]; split <;> positivity
  · apply (div_le_one scale_pos).mpr
    rw [show normalScale = ∫ x : ℝ, density x from (integral_gaussian rate).symm]
    apply integral_mono (step_integrable k) (integrable_exp_neg_mul_sq positive_rate)
    intro x; dsimp only [step]; split <;> simp [density,le_of_lt (exp_pos _)]

theorem errorCDF_mono : Monotone errorCDF := by
  intro a b hab; unfold errorCDF
  apply div_le_div_of_nonneg_right _ scale_pos.le
  apply integral_mono (step_integrable a) (step_integrable b)
  intro x; apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simp only [step]; split <;> split <;> (try omega) <;> norm_num

def errorMid (k : ℤ) : ℚ :=
  let c := cdf (((2*k+1 : ℤ) : ℚ)/(2*sigma : ℕ)) 1089
  (c.1+c.2)/2

/-- Maximum error of the thresholds actually visited by the native binary search. -/
noncomputable def cdfDiscrepancy : ℝ := Finset.univ.sup' Finset.univ_nonempty
  (fun i : errorCuts => |(errorMid (cutIndex i) : ℝ) - errorCDF (cutIndex i)|)

private theorem mid_close (k : ℤ) (a : -(errorLimit:ℤ) ≤ k) (b : k < errorLimit) :
    |(errorMid k : ℝ) - errorCDF k| ≤ cdfDiscrepancy := by
  let i : errorCuts := ⟨(k+errorLimit).toNat, by norm_num [errorLimit,sigma] at *; omega⟩
  have h : cutIndex i = k := by dsimp only [cutIndex,i]; rw [Int.toNat_of_nonneg (by omega)]; omega
  unfold cdfDiscrepancy; rw [← h]; exact (Finset.le_sup' (f := fun j : errorCuts =>
    |(errorMid (cutIndex j) : ℝ) - errorCDF (cutIndex j)|) (Finset.mem_univ i))

private theorem discrepancy_nonneg : 0 ≤ cdfDiscrepancy :=
  (abs_nonneg _).trans (mid_close 0 (by decide) (by decide))

/-- Even unordered approximate cut values work. Each branch certifies the side of the true cut. -/
private theorem locate_sides (u : ℚ) (lo hi k : ℤ) (a : -(errorLimit:ℤ) ≤ lo)
    (b : hi ≤ errorLimit) (l : lo ≤ k) (r : k < hi) :
    let y := locate (fun j => decide (u ≤ errorMid j)) lo hi
    (y ≤ k → (u:ℝ) ≤ errorCDF k + cdfDiscrepancy) ∧
    (k < y → errorCDF k - cdfDiscrepancy ≤ u) := by
  rw [locate]; simp only [show lo < hi by omega, dite_true, decide_eq_true_eq]
  let j := (lo+hi)/2
  have low : lo ≤ j := by dsimp [j]; omega
  have high : j < hi := by dsimp [j]; omega
  have sides := abs_le.mp (mid_close j (by omega) (by omega))
  change ( (if u ≤ errorMid j then _ else _) ≤ k → _ ) ∧
    (k < (if u ≤ errorMid j then _ else _) → _)
  split
  · rename_i yes
    have hu : (u:ℝ) ≤ errorMid j := by exact_mod_cast yes
    by_cases kj : k < j
    · exact locate_sides u lo j k a (by omega) l kj
    · have h := locate_range (fun z => decide (u ≤ errorMid z)) lo j low
      have m := errorCDF_mono (show j ≤ k by omega)
      exact ⟨fun _ => by linarith, fun bad => by dsimp only [j] at h; omega⟩
  · rename_i no
    have hu : (errorMid j : ℝ) < u := by exact_mod_cast lt_of_not_ge no
    by_cases kj : j < k
    · exact locate_sides u (j+1) hi k (by omega) b (by omega) r
    · have h := locate_range (fun z => decide (u ≤ errorMid z)) (j+1) hi (by omega)
      have m := errorCDF_mono (show k ≤ j by omega)
      exact ⟨fun bad => by dsimp only [j] at h; omega, fun _ => by linarith⟩
termination_by (hi-lo).toNat
decreasing_by all_goals omega

private theorem rank_mass {v : ℕ} (P : Word v → Prop) [DecidablePred P] (rank : Word v → ℕ)
    (inj : Function.Injective rank) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ w, P w → (rank w : ℝ) ≤ (2:ℝ)^v*c) :
    (mean fun w => if P w then (1:ℝ) else 0) ≤ c+1/(2:ℝ)^v := by
  let K := ⌊(2:ℝ)^v*c⌋₊
  let index (w : {w // P w}) : Fin (K+1) :=
    ⟨rank w.val, Nat.lt_succ_of_le (Nat.le_floor (bound w.val w.property))⟩
  have hit : Function.Injective index := fun _ _ h => Subtype.ext (inj (congrArg Fin.val h))
  have card : (Fintype.card {w // P w} : ℝ) ≤ K+1 := by
    exact_mod_cast (Fintype.card_le_of_injective index hit).trans_eq (Fintype.card_fin _)
  have floor := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^v) hc)
  have mass : (mean fun w => if P w then (1:ℝ) else 0) =
      (Fintype.card {w // P w} : ℝ)/(2:ℝ)^v := by
    simp [mean, Fintype.card_subtype,card_word]
  rw [mass, div_le_iff₀ (by positivity : (0:ℝ)<2^v), add_mul, one_div_mul_cancel (by positivity : (2:ℝ)^v ≠ 0)]
  dsimp only [K] at card; linarith

set_option exponentiation.threshold 2048 in
theorem error_search_cdf (i : errorCuts) :
    |(mean fun w : Word 1089 => if errorValue w ≤ cutIndex i then (1:ℝ) else 0) -
      errorCDF (cutIndex i)| ≤ cdfDiscrepancy + 1/(2:ℝ)^1089 := by
  let k := cutIndex i
  let M : ℝ := 2^1089
  have pos : 0 < M := by positivity
  let P (w : Word 1089) := errorValue w ≤ k
  have bounds (w : Word 1089) : (P w → (w.toNat:ℝ)+1/2 ≤ M*(errorCDF k+cdfDiscrepancy)) ∧
      (¬ P w → M*(errorCDF k-cdfDiscrepancy) ≤ (w.toNat:ℝ)+1/2) := by
    have lo : -(errorLimit:ℤ) ≤ k := by dsimp [k,cutIndex]; omega
    have hi : k < errorLimit := by dsimp only [k,cutIndex]; have := i.isLt; norm_num [errorLimit,sigma] at *; omega
    let u : ℚ := ((2*w.toNat+1:ℕ):ℚ)/2^1090
    have law := locate_sides u (-errorLimit) errorLimit k le_rfl le_rfl lo hi
    have mid : (u:ℝ) = ((w.toNat:ℝ)+1/2)/M := by dsimp [u,M]; push_cast; ring
    change (P w → _ ≤ _) ∧ (k < errorValue w → _ ≤ _) at law
    rw [mid] at law
    exact ⟨fun h => by linarith [(div_le_iff₀ pos).mp (law.1 h)],
      fun h => by linarith [(le_div_iff₀ pos).mp (law.2 (lt_of_not_ge h))]⟩
  have d := discrepancy_nonneg
  have r := errorCDF_range k
  have upper := rank_mass P BitVec.toNat (fun _ _ h => BitVec.eq_of_toNat_eq h)
    (errorCDF k+cdfDiscrepancy) (by linarith) (fun w h => by linarith [(bounds w).1 h])
  let rev (w : Word 1089) := 2^1089-1-w.toNat
  have revEq (w : Word 1089) : rev w + w.toNat + 1 = 2^1089 := by
    dsimp only [rev]; have := w.isLt; omega
  have lower := rank_mass (fun w => ¬P w) rev (fun a b h => BitVec.eq_of_toNat_eq (by
    have := revEq a; have := revEq b; omega)) (1-errorCDF k+cdfDiscrepancy) (by linarith) (by
      intro w hw
      have h : (rev w:ℝ) + w.toNat + 1 = M := by dsimp only [M]; exact_mod_cast revEq w
      change _ ≤ M*_; nlinarith only [h,(bounds w).2 hw])
  have comp : (mean fun w => if ¬P w then (1:ℝ) else 0) =
      1-(mean fun w => if P w then (1:ℝ) else 0) := by
    rw [← mean_const (A := Word 1089) 1, ← mean_sub]
    apply mean_congr; intro w; by_cases h : P w <;> simp [h]
  rw [comp] at lower
  apply abs_le.mpr; change -_ ≤ (mean fun w => if P w then _ else _) - errorCDF k ∧ _
  constructor <;> linarith

end NuSeal.OriginalScalar
