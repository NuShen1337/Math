import Theoretical.Source.EncodedCoverPublicCore
import Theoretical.Source.EncodedCoverShape
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
attribute [local irreducible] Fintype.card
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame ProjectionCover ProjectionGameRepetition Classical
variable [NumEnc DinurAlpha]
omit [NumEnc DinurAlpha] in
/-- Cardinal agreement is proved abstractly, never evaluated on the fixed alphabet. -/
theorem actual_card_eq_alphabet : Fintype.card DinurAlpha=alphabet := by
  unfold alphabet
  apply Fintype.card_congr
  exact Equiv.refl _

/-- The source data respects finite-instance irrelevance by an opaque proof. -/
theorem sourceData_heq (x : List Bool) :
    HEq (numberedData x)
      (RegularEndpointGame.diagonalized (RegCSPNumberedAdapter.data ((uniformGapGraph x).preprocess family))) := by
  unfold numberedData
  exact diagonalized_data_heq ((uniformGapGraph x).preprocess family) _ _

/-- The exact previously certified full-size source cover. -/
def sourceCover (x : List Bool) (t : Nat) : HolensteinBridge.TotalSource.BinaryCover :=
  NumberedFixedCover.cover (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
    (by have h := uniformOrder_pos x; rw [uniformOrder_eq x] at h; exact h) t

/-- Expose the current alphabet instance by equality, not concrete conversion. -/
theorem sourceCover_eq_current (x : List Bool) (t : Nat) :
    sourceCover x t = NumberedFixedCover.cover (α := DinurAlpha)
      ((uniformGapGraph x).preprocess family)
      (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t := by
  unfold sourceCover
  exact generic_cover_instances ((uniformGapGraph x).preprocess family) _ _ _ _ _ t

@[simp] theorem sourceCover_rows (x : List Bool) (t : Nat) :
    (sourceCover x t).rows = rowCount ((uniformGapGraph x).preprocess family).graph.order
      ((uniformGapGraph x).preprocess family).graph.deg alphabet t := by
  have h := generic_cover_rows (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
    (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t
  exact h.trans (congrArg (fun A => rowCount ((uniformGapGraph x).preprocess family).graph.order
    ((uniformGapGraph x).preprocess family).graph.deg A t) actual_card_eq_alphabet)

@[simp] theorem sourceCover_columns (x : List Bool) (t : Nat) :
    (sourceCover x t).columns = colCount ((uniformGapGraph x).preprocess family).graph.order
      ((uniformGapGraph x).preprocess family).graph.deg alphabet t := by
  have h := generic_cover_columns (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
    (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t
  have ha : Fintype.card DinurAlpha = alphabet := actual_card_eq_alphabet
  exact h.trans (congrArg (fun A => colCount ((uniformGapGraph x).preprocess family).graph.order
    ((uniformGapGraph x).preprocess family).graph.deg A t) ha)


/-- Public dimensions may be fixed at a reference source before the runtime key. -/
def sourceRowIndex (x : List Bool) (t : Nat) {V D : Nat}
    (hV : ((uniformGapGraph x).preprocess family).graph.order=V)
    (hD : ((uniformGapGraph x).preprocess family).graph.deg=D)
    (r : Fin (rowCount V D alphabet t)) : Fin (sourceCover x t).rows :=
  Fin.cast (by rw [sourceCover_rows,hV,hD]) r

def sourceColumnIndex (x : List Bool) (t : Nat) {V D : Nat}
    (hV : ((uniformGapGraph x).preprocess family).graph.order=V)
    (hD : ((uniformGapGraph x).preprocess family).graph.deg=D)
    (c : Fin (colCount V D alphabet t)) : Fin (sourceCover x t).columns :=
  Fin.cast (by rw [sourceCover_columns,hV,hD]) c


end NuSeal.Exploration.EncodedCover
