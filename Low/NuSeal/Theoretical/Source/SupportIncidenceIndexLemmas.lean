import Theoretical.Source.EncodedCoverPublicQuery
set_option maxRecDepth 8000
set_option maxHeartbeats 200000
attribute [local irreducible] Fintype.card
noncomputable section
namespace NuSeal.Exploration.SupportIncidenceCircuit
open Complexity SupportRegCSPBridge EncodedCover
variable [NumEnc DinurAlpha]
theorem source_row_index_val (x : List Bool) (t V D : Nat)
    (hV : ((uniformGapGraph x).preprocess family).graph.order=V)
    (hD : ((uniformGapGraph x).preprocess family).graph.deg=D)
    (r : Fin (rowCount V D alphabet t)) :
    (sourceRowIndex x t hV hD r).val=r.val := by
  exact Fin.val_cast _ r

theorem source_col_index_val (x : List Bool) (t V D : Nat)
    (hV : ((uniformGapGraph x).preprocess family).graph.order=V)
    (hD : ((uniformGapGraph x).preprocess family).graph.deg=D)
    (c : Fin (colCount V D alphabet t)) :
    (sourceColumnIndex x t hV hD c).val=c.val := by
  exact Fin.val_cast _ c
end NuSeal.Exploration.SupportIncidenceCircuit
#print axioms NuSeal.Exploration.SupportIncidenceCircuit.source_col_index_val
