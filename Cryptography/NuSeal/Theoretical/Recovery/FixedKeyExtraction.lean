import Theoretical.Transfer.ProbabilityBounds
import MathlibImports

namespace NuSeal

/-- Real-valued specification of the nearest-baseline rule, with a specified
tie convention. The integer-count implementation is defined below. -/
noncomputable def nearestBaseline (zero one probe : ℝ) : Bool :=
  if |probe - one| < |probe - zero| then true else false

/-- An executable exact-integer implementation. With a common positive sample
count, division is unnecessary; no real comparison oracle is used. -/
def nearestBaselineCounts (zero one probe : Int) : Bool :=
  decide (|probe - one| < |probe - zero|)

theorem count_rule_refines_real (zero one probe : Int) (samples : ℝ)
    (hsamples : 0 < samples) :
    nearestBaselineCounts zero one probe =
      nearestBaseline ((zero : ℝ) / samples) ((one : ℝ) / samples)
        ((probe : ℝ) / samples) := by
  have hdist : |(probe : ℝ) / samples - (one : ℝ) / samples| <
      |(probe : ℝ) / samples - (zero : ℝ) / samples| ↔
        |probe - one| < |probe - zero| := by
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hsamples,
      div_lt_div_iff_of_pos_right hsamples]
    exact_mod_cast (Iff.rfl : |probe - one| < |probe - zero| ↔
      |probe - one| < |probe - zero|)
  by_cases h : |probe - one| < |probe - zero|
  · simp [nearestBaselineCounts, nearestBaseline, hdist.mpr h, h]
  · have hn := mt hdist.mp h
    simp [nearestBaselineCounts, nearestBaseline, hn, h]

/-- Endpoint comparisons and estimation errors imply both distance bounds.
No independence or probability interpretation is used in this deterministic step. -/
theorem estimated_distance_bounds (correct wrong probe correctHat wrongHat probeHat
    zeta beta error : ℝ)
    (hgap : zeta ≤ |correct - wrong|)
    (hclose : |probe - correct| ≤ 2 * beta)
    (hc : |correctHat - correct| ≤ error)
    (hw : |wrongHat - wrong| ≤ error)
    (hp : |probeHat - probe| ≤ error) :
    |probeHat - correctHat| ≤ 2 * beta + 2 * error ∧
      zeta - 2 * beta - 2 * error ≤ |probeHat - wrongHat| := by
  have hc' : |correct - correctHat| ≤ error := by
    simpa only [abs_sub_comm] using hc
  have hp' : |probe - probeHat| ≤ error := by
    simpa only [abs_sub_comm] using hp
  have hclose' : |correct - probe| ≤ 2 * beta := by
    simpa only [abs_sub_comm] using hclose
  constructor
  · have h₁ := abs_sub_le probeHat probe correctHat
    have h₂ := abs_sub_le probe correct correctHat
    linarith
  · have h₁ := abs_sub_le correct probe wrong
    have h₂ := abs_sub_le probe probeHat wrong
    have h₃ := abs_sub_le probeHat wrongHat wrong
    linarith

theorem nearest_baseline_correct (zero one probe zeroHat oneHat probeHat
    zeta beta error : ℝ) (bit : Bool)
    (hz : 0 < zeta) (hgap : zeta ≤ one - zero)
    (hclose : |probe - (if bit then one else zero)| ≤ 2 * beta)
    (hzero : |zeroHat - zero| ≤ error)
    (hone : |oneHat - one| ≤ error)
    (hprobe : |probeHat - probe| ≤ error)
    (hbeta : beta ≤ zeta / 16) (herror : error ≤ zeta / 8) :
    nearestBaseline zeroHat oneHat probeHat = bit := by
  have hsep := baseline_estimator_separation zeta beta error hz hbeta herror
  have hgap' : zeta ≤ |one - zero| := le_trans hgap (le_abs_self _)
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hclose
    have hgap'' : zeta ≤ |zero - one| := by
      simpa only [abs_sub_comm] using hgap'
    have hd := estimated_distance_bounds zero one probe zeroHat oneHat probeHat
      zeta beta error hgap'' hclose hzero hone hprobe
    have hlt : |probeHat - zeroHat| < |probeHat - oneHat| := by
      linarith [hsep.1, hsep.2.1, hsep.2.2, hd.1, hd.2]
    simp [nearestBaseline, not_lt_of_ge (le_of_lt hlt)]
  | true =>
    simp only [↓reduceIte] at hclose
    have hd := estimated_distance_bounds one zero probe oneHat zeroHat probeHat
      zeta beta error hgap' hclose hone hzero hprobe
    have hlt : |probeHat - oneHat| < |probeHat - zeroHat| := by
      linarith [hsep.1, hsep.2.1, hsep.2.2, hd.1, hd.2]
    simp [nearestBaseline, hlt]

/-- A positive oriented baseline gap rules out the invalid endpoint case. -/
theorem common_selector_valid {W : Type*} (valid : W → Prop) (w : W)
    (zero one zeta beta : ℝ) (hz : 0 < zeta)
    (hgap : zeta ≤ one - zero) (hbeta : beta ≤ zeta / 16)
    (hinvalid : ¬valid w → |one - zero| ≤ 2 * beta) : valid w := by
  by_contra hn
  have h := hinvalid hn
  have hle := le_abs_self (one - zero)
  linarith

/-- One selector shared by every probe is recovered on the simultaneous
estimation-good event, and its executable relation check accepts. Endpoint
and concentration hypotheses are deliberately explicit, not cryptographic axioms. -/
theorem fixed_key_specification_extraction {length : Nat}
    (verify : (Fin length → Bool) → Bool) (selector : Fin length → Bool)
    (zero one zeroHat oneHat zeta beta error : ℝ)
    (probe probeHat : Fin length → ℝ)
    (hz : 0 < zeta) (hgap : zeta ≤ one - zero)
    (hbeta : beta ≤ zeta / 16) (herror : error ≤ zeta / 8)
    (hinvalid : verify selector ≠ true → |one - zero| ≤ 2 * beta)
    (hclose : ∀ j, verify selector = true →
      |probe j - (if selector j then one else zero)| ≤ 2 * beta)
    (hzero : |zeroHat - zero| ≤ error)
    (hone : |oneHat - one| ≤ error)
    (hprobe : ∀ j, |probeHat j - probe j| ≤ error) :
    (fun j => nearestBaseline zeroHat oneHat (probeHat j)) = selector ∧
      verify (fun j => nearestBaseline zeroHat oneHat (probeHat j)) = true := by
  have hv : verify selector = true :=
    common_selector_valid (fun w => verify w = true) selector zero one zeta beta
      hz hgap hbeta hinvalid
  have heq : (fun j => nearestBaseline zeroHat oneHat (probeHat j)) = selector := by
    funext j
    exact nearest_baseline_correct zero one (probe j) zeroHat oneHat (probeHat j)
      zeta beta error (selector j) hz hgap (hclose j hv) hzero hone (hprobe j)
      hbeta herror
  exact ⟨heq, by rw [heq]; exact hv⟩

/-- The actual count-based selector inherits the same verifier guarantee. -/
theorem fixed_key_count_extraction {length : Nat}
    (verify : (Fin length → Bool) → Bool) (selector : Fin length → Bool)
    (zero one zeta beta error samples : ℝ)
    (zeroCount oneCount : Int) (probe : Fin length → ℝ)
    (probeCount : Fin length → Int)
    (hsamples : 0 < samples) (hz : 0 < zeta) (hgap : zeta ≤ one - zero)
    (hbeta : beta ≤ zeta / 16) (herror : error ≤ zeta / 8)
    (hinvalid : verify selector ≠ true → |one - zero| ≤ 2 * beta)
    (hclose : ∀ j, verify selector = true →
      |probe j - (if selector j then one else zero)| ≤ 2 * beta)
    (hzero : |(zeroCount : ℝ) / samples - zero| ≤ error)
    (hone : |(oneCount : ℝ) / samples - one| ≤ error)
    (hprobe : ∀ j, |(probeCount j : ℝ) / samples - probe j| ≤ error) :
    (fun j => nearestBaselineCounts zeroCount oneCount (probeCount j)) = selector ∧
      verify (fun j => nearestBaselineCounts zeroCount oneCount (probeCount j)) = true := by
  simp_rw [count_rule_refines_real _ _ _ samples hsamples]
  exact fixed_key_specification_extraction verify selector zero one _ _ zeta beta error
    probe _ hz hgap hbeta herror hinvalid hclose hzero hone hprobe

end NuSeal
