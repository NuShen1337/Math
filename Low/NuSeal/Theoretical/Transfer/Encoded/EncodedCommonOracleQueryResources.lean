import Theoretical.Transfer.Encoded.EncodedCommonOracleQuery
import Theoretical.Transfer.Encoded.EncodedCommonOracleResources

/-! Exact resources for the actual one-challenge query wrapper. All original
KE primitive sites and the complete common oracle remain physically present. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG
variable {σ : Signature} {L k w keyBits kappa Lw contextWidth tapeWidth : Nat}

@[simp] theorem queryPreparation_oracleCost (price : σ.Op → Nat) (query : KE.Query Lw) :
    (queryPreparation (σ := σ) (keyBits := keyBits) (kappa := kappa) (contextWidth := contextWidth) query).program.oracleCost price = 0 := rfl
@[simp] theorem queryPreparation_constants (query : KE.Query Lw) :
    (queryPreparation (σ := σ) (keyBits := keyBits) (kappa := kappa) (contextWidth := contextWidth) query).program.constants = 2 := rfl
@[simp] theorem queryPreparation_gates (query : KE.Query Lw) :
    (queryPreparation (σ := σ) (keyBits := keyBits) (kappa := kappa) (contextWidth := contextWidth) query).program.gates = 0 := rfl
@[simp] theorem queryPreparation_calls (query : KE.Query Lw) :
    (queryPreparation (σ := σ) (keyBits := keyBits) (kappa := kappa) (contextWidth := contextWidth) query).program.calls = 0 := rfl

theorem queryController_oracleCost
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w)
    (query : KE.Query Lw) (price : (signature σ L k w contextWidth tapeWidth).Op → Nat) :
    (queryController M enc query).program.oracleCost price =
      enc.program.oracleCost (price ∘ Sum.inl)+(sampleCommonOracle M enc).program.oracleCost price := by
  simp [queryController,Circuit.keepInput,Circuit.select,Program.oracleCost]

theorem queryController_constants
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := k) M enc query).program.constants =
      2+enc.program.constants+(sampleCommonOracle (k := k) M enc).program.constants := by
  simp [queryController,Circuit.keepInput,Circuit.select,Program.constants,Nat.add_assoc]

theorem queryController_gates
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := k) M enc query).program.gates =
      enc.program.gates+(sampleCommonOracle (k := k) M enc).program.gates := by
  simp [queryController,Circuit.keepInput,Circuit.select,Program.gates]

theorem queryController_calls
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w) (query : KE.Query Lw) :
    (queryController (k := k) M enc query).program.calls =
      enc.program.calls+(sampleCommonOracle (k := k) M enc).program.calls := by
  simp [queryController,Circuit.keepInput,Circuit.select,Program.calls]

end NuSeal.EncodedCommonOracle
