import Theoretical.Source.EncodedCoverSource
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
attribute [local irreducible] Fintype.card
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame ProjectionCover ProjectionGameRepetition Classical
variable [NumEnc DinurAlpha]
/-- Final numbered incidence theorem. Query modes and descriptors use only the
public V,D,t,row,column, while the encoded source x is the runtime input. -/
theorem sourceCover_entry_query (x : List Bool) (t V D : Nat)
    (hV : ((uniformGapGraph x).preprocess family).graph.order=V)
    (hD : ((uniformGapGraph x).preprocess family).graph.deg=D) (hD0 : D=degree)
    (r : Fin (rowCount V D alphabet t)) (c : Fin (colCount V D alphabet t)) :
    coverQuery t (publicQueryInput (V := V) (D := D) (t := t) hD0
      (decodedRow V D alphabet t r).1 (decodedRow V D alphabet t r).2.val
      (decodedColumn V D alphabet t c) x) =
    (sourceCover x t).entry (sourceRowIndex x t hV hD r) (sourceColumnIndex x t hV hD c) := by
  subst V
  subst D
  have h := coverQuery_source_eq x t
    (decodedRow ((uniformGapGraph x).preprocess family).graph.order ((uniformGapGraph x).preprocess family).graph.deg alphabet t r).1 (decodedRow ((uniformGapGraph x).preprocess family).graph.order ((uniformGapGraph x).preprocess family).graph.deg alphabet t r).2.val
    (decodedColumn ((uniformGapGraph x).preprocess family).graph.order ((uniformGapGraph x).preprocess family).graph.deg alphabet t c)
  have hg := generic_named_entry (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
    (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t
    alphabet actual_card_eq_alphabet (actual_card_eq_alphabet ▸ (Fintype.card_pos (α := DinurAlpha)))
    (numberedData x) (sourceData_heq x) r c

  apply h.trans
  have hc := sourceCover_eq_current x t
  have he := generic_entry_cast_eq _ _ hc _ _
    (sourceCover_rows x t).symm
    (generic_named_rows (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
      (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t
      alphabet actual_card_eq_alphabet).symm
    (sourceCover_columns x t).symm
    (generic_named_columns (α := DinurAlpha) ((uniformGapGraph x).preprocess family)
      (by have hh := uniformOrder_pos x; rw [uniformOrder_eq x] at hh; exact hh) t
      alphabet actual_card_eq_alphabet).symm r c
  apply Eq.trans _ he.symm
  simpa only [sourceGame] using hg.symm


end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.coverQuery_source_eq
#print axioms NuSeal.Exploration.EncodedCover.sourceCover_entry_query
