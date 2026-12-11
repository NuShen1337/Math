import Theoretical.Hierarchy.Toda.TodaSharpBitSimulation
import Theoretical.Hierarchy.Advice.AdaptiveBitClosure

namespace NPOracle.TodaExistential.Timed

open BitEmit BitOracleTime BitOracleReplay SATQueryCertificate BitOracleCount
  ThresholdEncoding CountAccess

variable {f : List Bool → Nat} {L : List Bool → Prop}

theorem count_bit_reduction (hf : InSharpP f) :
    ∃ G : Generator, ∀ q, characteristic (CountAccess.bit TodaCountLift.exactCount) (G.generate q) =
      characteristic (CountAccess.bit f) q := by
  obtain ⟨C,hC⟩ := count_reduction hf
  obtain ⟨hi,hw⟩ := CountAccess.read (Writes.input (id : List Bool → List Bool))
  obtain ⟨G,hG⟩ := hi.unary.append (hw.map (g := C.generate) ⟨C,rfl⟩)
  refine ⟨G,fun q => ?_⟩
  rw [show G.generate q = unary (CountAccess.index q) ++ C.generate (argument q) from hG q,
    bit_query,hC,bit_eq]

theorem sharp_bit_bpp (h : EventuallyCount) (hf : InSharpP f) : BPPWithSAT (CountAccess.bit f) := by
  obtain ⟨G,hG⟩ := count_bit_reduction hf
  have eq : CountAccess.bit f = fun q => CountAccess.bit TodaCountLift.exactCount (G.generate q) := by
    funext q
    apply propext
    simpa only [characteristic,decide_eq_true_eq] using (Bool.eq_iff_iff.mp (hG q)).symm
  rw [eq]
  exact AdaptiveBit.preimage (count_bpp h) G

/-- Each bit request is charged separately. The outer machine's clock
is required only on the exact oracle, including for adaptive calls. -/
theorem sharp_bits_simulation (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpBits L) : InBPPNP L := by
  obtain ⟨g,hg,M,p,hm⟩ := hl
  exact bpp_np_iff_sat.mpr (AdaptiveBit.closed (sharp_bit_bpp (eventual_exact_iff_sat.mp h) hg) M p hm)

theorem sharp_bits_ph (h : EventuallyExactNP TodaCountLift.exactCount)
    (hl : InPSharpBits L) : InPH L :=
  sat_bpp_in_ph (bpp_np_iff_sat.mp (sharp_bits_simulation h hl))

end NPOracle.TodaExistential.Timed
