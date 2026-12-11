import Theoretical.Quantum.OrderedGramSchedule
import Theoretical.Quantum.OrderedBitPhase
import Theoretical.Quantum.PhasePlanBit

namespace NPOracle.OrderedGramSDP

open QuantumQuery

variable {a r : Nat} {width : Nat → Nat} {p : ℝ}

theorem phase_achieves_iff_linear_bit : PhaseAchieves a width r p ↔ LinearBitAchieves a width r p := by
  constructor
  · rintro ⟨B, finite, P, out, hp⟩
    let _ : Fintype B := finite
    obtain ⟨D, fd, Q, ⟨post, hpost⟩, h⟩ := phase_plan_to_bit_plan P r out
    exact ⟨D, fd, Q, ⟨post, fun t _ x => hpost t x⟩, fun i => (h i (parityLabel i)).symm ▸ hp i⟩
  · rintro ⟨B, finite, P, ⟨post, hpost⟩, hp⟩
    let _ : Fintype B := finite
    obtain ⟨Q, hQ⟩ := ordered_bit_plan_phase_form P r post hpost
    have h : PhaseAchieves a (stoppedWidth width r) r p :=
      ⟨B, finite, Q, P.output, fun i => (hQ i).symm ▸ hp i⟩
    exact phase_achieves_schedule_mono (fun t ht => by simp [stoppedWidth, ht]) h

/-- The exact ordered-parity Gram SDP for a fixed schedule of bit queries. -/
theorem gram_sdp_iff_linear_bit :
    Nonempty (FeasiblePoint a width r p) ↔ LinearBitAchieves a width r p :=
  gram_sdp_iff_phase_achieves.trans phase_achieves_iff_linear_bit

end NPOracle.OrderedGramSDP
