import Theoretical.Tiling.TilingTileSeedRecipeModel

namespace NPOracle.GridTiling.TilingTileSeedRecipe

variable {w d : Nat} (T : Instance w d) (tile : Fin d) (words : TilingLegalTM.Bound → List Bool)

private theorem legal_tape (f : Fields) (hw : f.count .width = List.replicate w ())
    (hwds : ∀ b, f.word (.bound b) = words b) (k : TilingLegalTM.Stack) :
    (legal k).contents f = (TilingLegalTM.start w words f.corner).stk k := by
  cases k with
  | inl k =>
    cases k <;> simp [legal, Seed.contents, TilingLegalTM.start, TilingLegalTM.ready, TilingLegalTM.config,
      StackBlockLink.stores, TilingLegalTM.controls, TilingLegalTM.baseTapes, hw, hwds]
  | inr k =>
    cases k with
    | bits k => cases k <;> rfl
    | count k => cases k <;> rfl
    | _ => rfl

private theorem edge_tape (e : TilingEdgeTM.Edge) (k : TilingEdgeTM.Stack) :
    (edge k).contents (value T tile words) = (TilingEdgeTM.start e w words).stk k := by
  cases k with
  | legal k =>
    let f := value T tile words
    have h : (edgeLegal k).contents f = (legal k).contents { f with corner := false } := by
      cases k with
      | inl k => cases k <;> rfl
      | inr k => rfl
    change (edgeLegal k).contents f = _
    rw [h]
    exact legal_tape words { f with corner := false } rfl (fun _ => rfl) k
  | parity k => cases k <;> rfl

private theorem marker_tape (mark : TilingFeatureMarkerTM.Marker) (k : TilingFeatureMarkerTM.Stack) :
    (marker mark k).contents (value T tile words) =
      (TilingFeatureMarkerTM.start mark w (TilingFeatureMarkerTM.slotWire w d mark) words).stk k := by
  cases k with
  | body k =>
    cases k with
    | edge inc k => exact edge_tape T tile words ⟨mark.job.matching,inc⟩ k
    | splice k => cases k with
      | argument f => cases f <;> rfl
      | _ => rfl
  | agreement k => cases k with
    | atom k => cases k <;> rfl
    | splice k => cases k with
      | argument f => cases f <;> rfl
      | _ => rfl
    | body => rfl

private theorem feature_tape (k : TilingAllFeaturesTM.Stack) :
    (feature k).contents (value T tile words) = (TilingAllFeaturesTM.start w d words).stk k := by
  cases k with
  | realMark k => exact marker_tape T tile words .real k
  | matching m k => cases k with
    | presence k => exact marker_tape T tile words (.presence m) k
    | row col k => cases k <;> rfl
    | _ => rfl
  | _ => rfl

private theorem check_tape (k : TilingAllChecksTM.Stack) :
    (check k).contents (value T tile words) = (TilingAllChecksTM.start T tile words).stk k := by
  cases k with
  | identity k => cases k with
    | flags k => cases k with
      | count h => cases h <;> rfl
      | _ => rfl
    | stream k => cases k <;> rfl
    | _ => rfl
  | matching m k => cases k with
    | edge inc k => exact edge_tape T tile words ⟨m,inc⟩ k
    | checks k => cases k with
      | schedule k => cases k with
        | flags k => cases k with
          | count h => cases h <;> rfl
          | _ => rfl
        | pair k => cases k with
          | rules => change _ = ThresholdEncoding.encodeTable (permitted T m.1) ++ []; simp [check, value, Seed.contents]
          | _ => rfl
      | stream k => cases k <;> rfl
  | _ => rfl

/-- The finite recipe identifies the exact input of every tape of the
single-tile compiler from the bounds, rules, counters, and corner flag. -/
theorem recipe_exact (k : TilingTilePayloadTM.Stack) :
    (recipe k).contents (value T tile words) = (TilingTilePayloadTM.start T tile words).stk k := by
  cases k with
  | legal k => exact legal_tape words (value T tile words) rfl (fun _ => rfl) k
  | features k => exact feature_tape T tile words k
  | checks k => exact check_tape T tile words k
  | _ => rfl

end NPOracle.GridTiling.TilingTileSeedRecipe
