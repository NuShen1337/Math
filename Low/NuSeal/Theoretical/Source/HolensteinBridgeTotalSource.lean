import Theoretical.Source.HolensteinBridgeSource

/-! Total finite binary exact-cover map. All input branches are explicit:
zero vertices use a fixed YES instance; an empty diagonal local constraint
uses a fixed uncovered-row NO instance; all other inputs use the real
repeated-game incidence. This is a finite semantic map, not an FP claim. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.Exploration.HolensteinBridge.TotalSource
open ProjectionCover SmallPartitionSystem

/-- A literal finite binary incidence table with a positive feasible threshold. -/
structure BinaryCover where
  rows : Nat
  columns : Nat
  threshold : Nat
  threshold_pos : 0<threshold
  threshold_le_columns : threshold≤columns
  entry : Fin rows → Fin columns → Bool

namespace BinaryCover

def Covers (S : BinaryCover) (U : Finset (Fin S.columns)) : Prop :=
  ∀ r, ∃ c∈U, S.entry r c=true

def ExactCovers (S : BinaryCover) (U : Finset (Fin S.columns)) : Prop :=
  ∀ r, ∃! c, c∈U ∧ S.entry r c=true

/-- Exactly K selected columns cover each row exactly once. -/
def Yes (S : BinaryCover) : Prop :=
  ∃ U : Finset (Fin S.columns), U.card=S.threshold ∧ S.ExactCovers U

/-- Every ordinary cover, including non-exact covers, has size strictly above 32K. -/
def No (S : BinaryCover) : Prop :=
  ∀ U : Finset (Fin S.columns), S.Covers U → 32*S.threshold<U.card

end BinaryCover

def fixedYes : BinaryCover := ⟨1,1,1,by decide,by decide,fun _ _ => true⟩
def fixedNo : BinaryCover := ⟨1,1,1,by decide,by decide,fun _ _ => false⟩

theorem fixedYes_yes : fixedYes.Yes := by
  change ∃ U : Finset (Fin 1), U.card=1 ∧
    ∀ r : Fin 1, ∃! c : Fin 1, c∈U ∧ (true : Bool)=true
  refine ⟨Finset.univ,by simp,?_⟩
  intro r
  refine ⟨0,⟨Finset.mem_univ _,rfl⟩,?_⟩
  intro c _
  exact Subsingleton.elim _ _

theorem fixedNo_no : fixedNo.No := by
  intro U hcover
  obtain ⟨c,_,hc⟩ := hcover (⟨0,by decide⟩ : Fin 1)
  change (false : Bool)=true at hc
  cases hc

abbrev Row (m E : Nat) := Fin E × {s : Finset (Fin m) // s∈points m 128}

def rowIndex (m E : Nat) : Row m E ≃ Fin (Fintype.card (Row m E)) := Fintype.equivFin _
def colIndex (q m n : Nat) : Column q q m n ≃ Fin (Fintype.card (Column q q m n)) :=
  Fintype.equivFin _

/-- Every row and every column is explicitly reindexed to a finite natural interval. -/
def fromGame {q m n E : Nat} (g : Game q q m n E) (hq : 0<q) (hm : 0<m) (hn : 0<n) :
    BinaryCover where
  rows := Fintype.card (Row m E)
  columns := Fintype.card (Column q q m n)
  threshold := q+q
  threshold_pos := by omega
  threshold_le_columns := by
    simp only [Column,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have hl := Nat.mul_le_mul_left q hm
    have hr := Nat.mul_le_mul_left q hn
    omega
  entry r c :=
    let row := (rowIndex m E).symm r
    incidence g row.1 row.2.val ((colIndex q m n).symm c)

@[simp] theorem fromGame_entry {q m n E : Nat} (g : Game q q m n E)
    (hq : 0<q) (hm : 0<m) (hn : 0<n) (r : Row m E) (c : Column q q m n) :
    (fromGame g hq hm hn).entry (rowIndex m E r) (colIndex q m n c)=
      incidence g r.1 r.2.val c := by
  simp only [fromGame,Equiv.symm_apply_apply]

theorem fromGame_dimensions {q m n E : Nat} (g : Game q q m n E)
    (hq : 0<q) (hm : 0<m) (hn : 0<n) :
    (fromGame g hq hm hn).rows=E*(points m 128).card ∧
    (fromGame g hq hm hn).rows≤E*(129*(m+1)^128) ∧
    (fromGame g hq hm hn).columns=q*m+q*n ∧
    (fromGame g hq hm hn).threshold=q+q := by
  have hr : (fromGame g hq hm hn).rows=E*(points m 128).card := by
    simp [fromGame,Row,Fintype.card_coe]
  refine ⟨hr,?_,?_,rfl⟩
  · rw [hr]
    exact Nat.mul_le_mul_left E (points_card_le m 128)
  · simp [fromGame,Column]

/-- Reindexing preserves the exact selected family and its cardinality. -/
theorem fromGame_yes {q m n E : Nat} (g : Game q q m n E)
    (hq : 0<q) (hm : 0<m) (hn : 0<n)
    (F : Finset (Column q q m n)) (hcard : F.card=q+q)
    (hexact : ∀ e s, ∃! c, c∈F ∧ incidence g e s c=true) :
    (fromGame g hq hm hn).Yes := by
  refine ⟨F.image (colIndex q m n),?_,?_⟩
  · change (F.image (colIndex q m n)).card=q+q
    exact (Finset.card_image_of_injective _ (colIndex q m n).injective).trans hcard
  · intro r
    obtain ⟨row,rfl⟩ := (rowIndex m E).surjective r
    obtain ⟨c,⟨hc,hit⟩,hunique⟩ := hexact row.1 row.2.val
    refine ⟨colIndex q m n c,⟨Finset.mem_image.mpr ⟨c,hc,rfl⟩,?_⟩,?_⟩
    · rw [fromGame_entry]
      exact hit
    · intro j hj
      obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hj.1
      rw [fromGame_entry] at hj
      exact congrArg (colIndex q m n) (hunique c' ⟨hc',hj.2⟩)

/-- Every indexed ordinary cover decodes to a cover of every original edge. -/
theorem fromGame_cover_to_edges {q m n E : Nat} (g : Game q q m n E)
    (hq : 0<q) (hm : 0<m) (hn : 0<n)
    (U : Finset (Fin (fromGame g hq hm hn).columns))
    (hU : (fromGame g hq hm hn).Covers U) :
    ∀ e, CoversEdge g 128 e (U.image (colIndex q m n).symm) := by
  intro e s hs
  let row : Row m E := (e,⟨s,hs⟩)
  obtain ⟨j,hj,hentry⟩ := hU (rowIndex m E row)
  let c := (colIndex q m n).symm j
  have hjc : colIndex q m n c=j := Equiv.apply_symm_apply _ _
  refine ⟨c,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
  rw [←hjc,fromGame_entry] at hentry
  exact hentry

theorem fromGame_no {q m n E : Nat} (g : Game q q m n E)
    (hq : 0<q) (hm : 0<m) (hn : 0<n)
    (hsound : ∀ F : Finset (Column q q m n),
      (∀ e, CoversEdge g 128 e F) → 32*(q+q)<F.card) :
    (fromGame g hq hm hn).No := by
  intro U hU
  have hh := hsound (U.image (colIndex q m n).symm)
    (fromGame_cover_to_edges g hq hm hn U hU)
  have hc : (U.image (colIndex q m n).symm).card=U.card :=
    Finset.card_image_of_injective _ (colIndex q m n).symm.injective
  rwa [hc] at hh

variable {α : Type} [Fintype α] [Nonempty α]

/-- A total finite map, including the two exceptional branches. -/
def totalCover (t : Nat) (R : Complexity.RegCSP α) : BinaryCover := by
  classical
  exact if hz : R.graph.order=0 then fixedYes else
    if RegularConstraintGame.LocallySatisfiable (RegularEndpointGame.diagonalized
        (RegCSPFiniteAdapter.data R)) then
      fromGame (sourceRepeatedGame R t)
        (Nat.pow_pos (Nat.mul_pos (Nat.pos_of_ne_zero hz) R.graph.deg_pos))
        (Nat.pow_pos Fintype.card_pos)
        (Nat.pow_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
    else fixedNo

/-- Perfect completeness is total, including empty graphs. -/
theorem totalCover_yes (t : Nat) (R : Complexity.RegCSP α) (hsat : R.Satisfiable) :
    (totalCover t R).Yes := by
  classical
  unfold totalCover
  split
  · exact fixedYes_yes
  · rw [ite_eq_left (RegCSPFiniteAdapter.locally_satisfiable_of_satisfiable R hsat)]
    obtain ⟨F,hcard,hexact⟩ := source_repeated_exact_cover R t hsat
    exact fromGame_yes _ _ _ _ F hcard hexact

/-- One t is fixed before every actual source input. Neither order nor local
satisfiability is assumed: the constructed map handles all finite cases. -/
theorem fixed_total_semantic_gap32 (gap : ℚ) (hgap : 0<gap) :
    ∃ t : Nat, 0<t ∧ ∀ R : Complexity.RegCSP α,
      (R.Satisfiable → (totalCover t R).Yes) ∧
      (gap≤R.unsatVal → (totalCover t R).No) := by
  classical
  obtain ⟨t,ht,hgapCover⟩ := fixed_source_exact_cover_gap32 (α := α) gap hgap
  refine ⟨t,ht,fun R => ⟨totalCover_yes t R,?_⟩⟩
  intro hunsat
  have hpos := source_order_pos_of_positive_gap R gap hgap hunsat
  unfold totalCover
  rw [dite_eq_right (Nat.ne_of_gt hpos)]
  split
  · rename_i hloc
    exact fromGame_no _ _ _ _ ((hgapCover R).2 hloc hunsat)
  · exact fixedNo_no

/-- Explicit polynomial row/column/threshold bounds for each fixed t and alphabet. -/
theorem totalCover_bounds (t : Nat) (R : Complexity.RegCSP α) :
    (totalCover t R).rows ≤
      1+(RegularConstraintGame.edgeCount R.graph.order R.graph.deg)^t *
        (129*((Fintype.card α)^t+1)^128) ∧
    (totalCover t R).columns ≤
      1+(R.graph.order*R.graph.deg)^t*(Fintype.card α)^t+
        (R.graph.order*R.graph.deg)^t*(Fintype.card α*Fintype.card α)^t ∧
    (totalCover t R).threshold ≤ 1+2*(R.graph.order*R.graph.deg)^t := by
  classical
  unfold totalCover
  split
  · simp only [fixedYes]
    omega
  · split
    · obtain ⟨_,hr,hc,hk⟩ := fromGame_dimensions (sourceRepeatedGame R t) _ _ _
      refine ⟨?_,?_,?_⟩
      · omega
      · rw [hc]
        omega
      · rw [hk]
        omega
    · simp only [fixedNo]
      omega

end NuSeal.Exploration.HolensteinBridge.TotalSource

#print axioms NuSeal.Exploration.HolensteinBridge.TotalSource.fixed_total_semantic_gap32
#print axioms NuSeal.Exploration.HolensteinBridge.TotalSource.totalCover_bounds
