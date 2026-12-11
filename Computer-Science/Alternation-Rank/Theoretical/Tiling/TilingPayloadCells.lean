import Theoretical.Tiling.TilingTilePayloadTMModel

namespace NPOracle.GridTiling.TilingTilePayloadTM

private class Cell (α : Type) where
  finite : Fintype α
  inhabited : Inhabited α

local instance {α : Type} [Fintype α] [Inhabited α] : Cell α := ⟨inferInstance, inferInstance⟩
local instance : Inhabited FormulaSpliceTM.Piece := ⟨.literal false⟩
local instance : Inhabited TilingCheckStreamTM.Piece := ⟨.wire⟩
local instance : Inhabited TilingLocalTestTM.Test := ⟨.literal false⟩

local instance (k : TilingComparisonTM.Stack) : Cell (TilingComparisonTM.Alphabet k) := by cases k <;> infer_instance

local instance (k : TilingLegalTM.Stack) : Cell (TilingLegalTM.Alphabet k) := by
  cases k with
  | inl k => cases k <;> infer_instance
  | inr k => exact inferInstanceAs (Cell (TilingComparisonTM.Alphabet k))

local instance (k : TilingParityTM.Stack) : Cell (TilingParityTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingEdgeTM.Stack) : Cell (TilingEdgeTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : FormulaWireBlockTM.Stack) : Cell (FormulaWireBlockTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : FormulaSpliceTM.Stack) : Cell (FormulaSpliceTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingPredecessorTM.Stack) : Cell (TilingPredecessorTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingAgreementTM.Stack) : Cell (TilingAgreementTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingKeyAddressTM.Stack) : Cell (TilingKeyAddressTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingKeyInputTM.Stack) : Cell (TilingKeyInputTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingKeyTestTM.Stack) : Cell (TilingKeyTestTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingKeyRowTM.Stack) : Cell (TilingKeyRowTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingLocalTestTM.Stack) : Cell (TilingLocalTestTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingFeatureMarkerTM.Stack) : Cell (TilingFeatureMarkerTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingFeatureBlockTM.Stack) : Cell (TilingFeatureBlockTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingAllFeaturesTM.Stack) : Cell (TilingAllFeaturesTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingEqualityFlagsTM.Stack) : Cell (TilingEqualityFlagsTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingPairRequestsTM.Stack) : Cell (TilingPairRequestsTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingPairScheduleTM.Stack) : Cell (TilingPairScheduleTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingCheckStreamTM.Stack) : Cell (TilingCheckStreamTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingMatchingChecksTM.Stack) : Cell (TilingMatchingChecksTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingMatchingBlockTM.Stack) : Cell (TilingMatchingBlockTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingIdentityChecksTM.Stack) : Cell (TilingIdentityChecksTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : TilingAllChecksTM.Stack) : Cell (TilingAllChecksTM.Alphabet k) := by cases k <;> infer_instance
local instance (k : Stack) : Cell (Alphabet k) := by cases k <;> infer_instance

instance cellFintype (k : Stack) : Fintype (Alphabet k) := (inferInstance : Cell (Alphabet k)).finite
instance cellInhabited (k : Stack) : Inhabited (Alphabet k) := (inferInstance : Cell (Alphabet k)).inhabited

end NPOracle.GridTiling.TilingTilePayloadTM
