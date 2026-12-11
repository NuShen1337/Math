import Theoretical.Source.EncodedCoverPublic
set_option maxRecDepth 8000
set_option maxHeartbeats 200000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity ProjectionCover RegularConstraintGame Classical
open HolensteinBridge.TotalSource
/-- Cardinality does not depend on which enumeration instance is used. -/
theorem same_type_cardinality (T : Type) (left right : Fintype T) :
    @Fintype.card T left = @Fintype.card T right :=
  @Fintype.card_congr T T left right (Equiv.refl T)

/-- Numbering transport is independent of the choice of finite enumeration instance. -/
theorem diagonalized_data_heq {α : Type} (R : RegCSP α)
    [NumEnc R.graph.V] [NumEnc R.graph.D] [NumEnc α] (I J : Fintype α) :
    HEq (@RegularEndpointGame.diagonalized R.graph.order R.graph.deg (@Fintype.card α I)
      (@RegCSPNumberedAdapter.data α I R _ _ _))
      (@RegularEndpointGame.diagonalized R.graph.order R.graph.deg (@Fintype.card α J)
      (@RegCSPNumberedAdapter.data α J R _ _ _)) := by
  have h : I=J := Subsingleton.elim _ _
  cases h
  rfl

/-- The entire finite cover, including its public enumeration, is independent
of the finite instance chosen for the same alphabet type. -/
theorem generic_cover_instances {α : Type} (R : RegCSP α)
    [NumEnc R.graph.V] [NumEnc R.graph.D] [NumEnc α]
    (I J : Fintype α) (N M : Nonempty α) (hV : 0<R.graph.order) (t : Nat) :
    @NumberedFixedCover.cover α I N _ R _ _ hV t =
      @NumberedFixedCover.cover α J M _ R _ _ hV t := by
  have h : I=J := Subsingleton.elim _ _
  cases h
  rfl

/-- Transport an entry across equality of whole covers, keeping public indices fixed. -/
theorem generic_entry_cast_eq (S T : BinaryCover) (h : S=T) (M J : Nat)
    (hSM : M=S.rows) (hTM : M=T.rows) (hSJ : J=S.columns) (hTJ : J=T.columns)
    (r : Fin M) (c : Fin J) :
    S.entry (Fin.cast hSM r) (Fin.cast hSJ c) =
      T.entry (Fin.cast hTM r) (Fin.cast hTJ c) := by
  cases h
  rfl

section
variable {α : Type} [Fintype α] [Nonempty α] [NumEnc α]
    (R : RegCSP α) [NumEnc R.graph.V] [NumEnc R.graph.D]
    (hV : 0<R.graph.order) (t : Nat)

theorem generic_cover_rows :
    (NumberedFixedCover.cover R hV t).rows =
      rowCount R.graph.order R.graph.deg (Fintype.card α) t := by
  change @Fintype.card (Row ((Fintype.card α)^t)
    ((edgeCount R.graph.order R.graph.deg)^t)) _ = _
  apply same_type_cardinality

theorem generic_cover_columns :
    (NumberedFixedCover.cover R hV t).columns =
      colCount R.graph.order R.graph.deg (Fintype.card α) t := by
  change @Fintype.card (Column ((R.graph.order*R.graph.deg)^t)
    ((R.graph.order*R.graph.deg)^t) ((Fintype.card α)^t)
    ((Fintype.card α*Fintype.card α)^t)) _ = _
  apply same_type_cardinality

theorem generic_cover_entry
    (r : Fin (rowCount R.graph.order R.graph.deg (Fintype.card α) t))
    (c : Fin (colCount R.graph.order R.graph.deg (Fintype.card α) t)) :
    (NumberedFixedCover.cover R hV t).entry
        (Fin.cast (generic_cover_rows R hV t).symm r)
        (Fin.cast (generic_cover_columns R hV t).symm c) =
      if LocallySatisfiable (RegularEndpointGame.diagonalized (RegCSPNumberedAdapter.data R)) then
        incidence (NumberedGapSource.sourceRepeatedGame R t)
          (decodedRow R.graph.order R.graph.deg (Fintype.card α) t r).1
          (decodedRow R.graph.order R.graph.deg (Fintype.card α) t r).2.val
          (decodedColumn R.graph.order R.graph.deg (Fintype.card α) t c)
      else false := by
  rfl

theorem generic_named_rows (A : Nat) (hA : Fintype.card α=A) :
    (NumberedFixedCover.cover R hV t).rows = rowCount R.graph.order R.graph.deg A t :=
  (generic_cover_rows R hV t).trans (congrArg (fun B => rowCount R.graph.order R.graph.deg B t) hA)

theorem generic_named_columns (A : Nat) (hA : Fintype.card α=A) :
    (NumberedFixedCover.cover R hV t).columns = colCount R.graph.order R.graph.deg A t :=
  (generic_cover_columns R hV t).trans (congrArg (fun B => colCount R.graph.order R.graph.deg B t) hA)

/-- Abstract alphabet transport avoids evaluating any concrete finite cardinality. -/
theorem generic_named_entry (A : Nat) (hA : Fintype.card α=A) (hpos : 0<A)
    (g : Data R.graph.order R.graph.deg A)
    (hg : HEq g (RegularEndpointGame.diagonalized (RegCSPNumberedAdapter.data R)))
    (r : Fin (rowCount R.graph.order R.graph.deg A t))
    (c : Fin (colCount R.graph.order R.graph.deg A t)) :
    (NumberedFixedCover.cover R hV t).entry
        (Fin.cast (generic_named_rows R hV t A hA).symm r)
        (Fin.cast (generic_named_columns R hV t A hA).symm c) =
      if LocallySatisfiable g then
        incidence (ProjectionGameRepetition.repeated (game g hpos) t)
          (decodedRow R.graph.order R.graph.deg A t r).1
          (decodedRow R.graph.order R.graph.deg A t r).2.val
          (decodedColumn R.graph.order R.graph.deg A t c)
      else false := by
  subst A
  have hh := eq_of_heq hg
  subst g
  exact generic_cover_entry R hV t r c

end
end NuSeal.Exploration.EncodedCover
