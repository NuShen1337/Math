import Theoretical.Hierarchy.FixedMod.FixedModH2
import Theoretical.Hierarchy.H2.H2Lowness
import Theoretical.Hierarchy.H2.H2Closure

namespace NPOracle.FixedModH2

open TodaExistential.Timed BitOracleTime

/-- Every `FixedModField.UniformCheckable` checker satisfies
`H2Lowness.UniformCheckable` verbatim on the same oracle machine. -/
theorem uniformCheckable_to_h2 {O : List Bool → Prop}
    (h : FixedModField.UniformCheckable O) : H2Lowness.UniformCheckable O := by
  rcases h with ⟨M, coins, time, spec⟩
  refine ⟨M, coins, time, ?_, ?_, ?_⟩
  · intro A w r
    obtain ⟨out, hrun, _, _, _⟩ := spec A w
    exact ⟨out r, hrun r⟩
  · intro w
    obtain ⟨out, hrun, _, hcomp, _⟩ := spec (characteristic O) w
    refine le_trans (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)) (hcomp rfl)
    intro heq
    apply hr
    simpa [heq] using hrun r
  · intro A w
    obtain ⟨out, hrun, _, _, hsound⟩ := spec A w
    refine le_trans (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => ?_)) hsound
    have huniq := H2Lowness.returns_unique (hrun r) hr
    cases ho : out r with
    | none => simp [ho] at huniq
    | some b => simp [ho] at huniq; rw [huniq]

/-- The single canonical `H2Lowness.ArvindKoblerNPMVLowness` interface implies
`FixedModH2.AKLownessHypothesis`. -/
theorem akLowness_of_h2 (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    AKLownessHypothesis := by
  intro O hchk hadv L ⟨B, hclk, hboth⟩
  exact ak O (uniformCheckable_to_h2 hchk) hadv L
    (H2Lowness.shift_batch_to_sigma_two_oracle hclk hboth)

/-- Unconditional single-valued (`NPSV/poly`) fixed-modulus collapse upgraded to
`H2Closure.H2Collapse` (including arbitrary-NP-oracle `InZPPNP`). -/
theorem h2Collapse_of_equalities (h : H2Equalities) : H2Closure.H2Collapse := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3.trans H2Closure.zpp_np_eq_restart_sat.symm,
    H2Closure.zpp_np_eq_restart_sat, h4, h5⟩

/-- Fixed-modulus H2 collapse directly under `H2Lowness.ArvindKoblerNPMVLowness`. -/
theorem fixed_mod_h2_collapse (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : InBPPNPBatch (FixedModUniform.modLanguage q₀))
    (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    H2Closure.H2Collapse :=
  h2Collapse_of_equalities (fixed_mod_h2_equalities q₀ hq h (akLowness_of_h2 ak))

/-- Class-form fixed-modulus H2 collapse directly under `H2Lowness.ArvindKoblerNPMVLowness`. -/
theorem fixed_mod_h2_collapse_of_class (q₀ : Nat) (hq : 2 ≤ q₀)
    (h : ∀ L, FixedModUniform.InModP q₀ L → InBPPNPBatch L)
    (ak : H2Lowness.ArvindKoblerNPMVLowness) :
    H2Closure.H2Collapse :=
  h2Collapse_of_equalities (fixed_mod_h2_equalities_of_class q₀ hq h (akLowness_of_h2 ak))

end NPOracle.FixedModH2
