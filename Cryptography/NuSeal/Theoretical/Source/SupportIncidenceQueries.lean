import Theoretical.Source.SupportPublicSource
import Theoretical.Source.EncodedCoverResourceBounds
import Theoretical.Source.EncodedCoverPublicQuery
import Theoretical.Source.SupportIncidenceIndexLemmas

/-! Actual all-output NAND circuits for the single uniform incidence predicate.
The complete public query template family is fixed at the all-false reference
key. One polynomial bounds every circuit before any public f is selected. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
attribute [local irreducible] Fintype.card
noncomputable section
namespace NuSeal.Exploration.SupportIncidenceCircuit
open Complexity NandArithmetic SupportRegCSPBridge SupportCNFBridge EncodedCover
open HolensteinBridge.TotalSource
local instance : NumEnc DinurAlpha := NumEnc.ofFintype DinurAlpha

abbrev width {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :=
  SupportPublicSource.rows f t * SupportPublicSource.columns f t

/-- The encoded-source cover is the certified support cover, with all finite
instance differences handled by equality of the whole cover. -/
theorem sourceCover_support_eq {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    sourceCover (SAT.CNF.encode (supportCNF f key)) t = SupportFixedCover.cover f key t := by
  unfold sourceCover SupportFixedCover.cover uniformSourceRegCSP
  exact generic_cover_instances
    ((uniformGapGraph (SAT.CNF.encode (supportCNF f key))).preprocess family) _ _ _ _ _ t

theorem rows_shape {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :
    SupportPublicSource.rows f t = rowCount
      (uniformSourceRegCSP f (fun _ => false)).graph.order
      (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t := by
  have he := congrArg BinaryCover.rows (sourceCover_support_eq f (fun _ => false) t)
  have hs := sourceCover_rows (SAT.CNF.encode (supportCNF f (fun _ => false))) t
  exact he.symm.trans hs

theorem columns_shape {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :
    SupportPublicSource.columns f t = colCount
      (uniformSourceRegCSP f (fun _ => false)).graph.order
      (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t := by
  have he := congrArg BinaryCover.columns (sourceCover_support_eq f (fun _ => false) t)
  have hs := sourceCover_columns (SAT.CNF.encode (supportCNF f (fun _ => false))) t
  exact he.symm.trans hs

def templates {r k : Nat} (f : Circuit (1+r) k) (t : Nat) :
    Fin (width f t) → List (BitSource k) := fun i =>
  let rc : Fin (SupportPublicSource.rows f t) × Fin (SupportPublicSource.columns f t) :=
    finProdFinEquiv.symm i
  publicTemplate (uniformSourceRegCSP f (fun _ => false)).graph.order
    (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t degree
    (uniformSourceRegCSP_degree f (fun _ => false)) (supportTemplate f) (Fin.cast (rows_shape f t) rc.1) (Fin.cast (columns_shape f t) rc.2)

theorem templates_polynomial (t : Nat) :
    ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k) (i : Fin (width f t)),
      (templates f t i).length≤C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,b,horder⟩ := uniformSourceRegCSP_order_polynomial
  refine ⟨2*Fintype.card (Mode alphabet degree t)+124+6*t*(C*degree+1),b+2,?_⟩
  intro r k f i
  let rc : Fin (SupportPublicSource.rows f t) × Fin (SupportPublicSource.columns f t) :=
    finProdFinEquiv.symm i
  exact publicTemplate_length_of_polynomial_bounds
    (uniformSourceRegCSP_order_pos f (fun _ => false))
    (uniformSourceRegCSP f (fun _ => false)).graph.deg_pos
    (uniformSourceRegCSP_degree f (fun _ => false)) (by omega)
    (horder r k f (fun _ => false)) (supportTemplate f) (supportTemplate_length_quadratic f)
    (Fin.cast (rows_shape f t) rc.1) (Fin.cast (columns_shape f t) rc.2)

theorem width_polynomial (t : Nat) :
    ∃ C d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      width f t≤C*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,d,h⟩ := SupportFixedCover.size_polynomial t
  refine ⟨C^2,2*d,fun r k f => ?_⟩
  have hh := h r k f (fun _ => false)
  let B := SupportFixedCover.cover f (fun _ => false) t
  have hsum : B.rows+B.columns≤C*(f.gates+f.wires+k+2)^d :=
    (Nat.le_add_right (B.rows+B.columns) B.threshold).trans
      ((Nat.le_add_right ((B.rows+B.columns)+B.threshold) 1).trans hh)
  have hr : SupportPublicSource.rows f t≤C*(f.gates+f.wires+k+2)^d :=
    (Nat.le_add_right B.rows B.columns).trans hsum
  have hc : SupportPublicSource.columns f t≤C*(f.gates+f.wires+k+2)^d :=
    (Nat.le_add_left B.columns B.rows).trans hsum

  calc
    width f t ≤ (C*(f.gates+f.wires+k+2)^d)*(C*(f.gates+f.wires+k+2)^d) := Nat.mul_le_mul hr hc
    _=C^2*(f.gates+f.wires+k+2)^(2*d) := by rw [Nat.mul_comm 2 d,pow_mul]; ring

/-- All actual query outputs and their replicated gates are realized jointly.
The only execution input is the key and one ignored constant-synthesis seed. -/
theorem exists_query_circuits (t : Nat) :
    ∃ A d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      ∃ c : Circuit (k+1) (width f t),
        (∀ (input : Fin (k+1) → Bool) (i : Fin (width f t)), c.eval input i =
          coverQuery t ((templates f t i).map (BitSource.eval (fun j => input j.castSucc)))) ∧
        c.gates≤A*(f.gates+f.wires+k+2)^d := by
  obtain ⟨C,p,hwidth⟩ := width_polynomial t
  obtain ⟨D,q,hlen⟩ := templates_polynomial t
  obtain ⟨A,d,hcompile⟩ := PredicateTemplates.compile_polynomial_templates
    (coverQuery_pred t) C p D q
  refine ⟨A,d,fun r k f => ?_⟩
  obtain ⟨c,he,hg⟩ := hcompile (f.gates+f.wires+k+2) k (width f t)
    (templates f t) (by omega) (hwidth r k f) (hlen r k f)
  refine ⟨c,?_,hg⟩
  intro input i
  simpa only [Bool.decide_eq_true] using he input i


/-- Evaluating a fixed public template substitutes only the original key bits. -/
theorem templates_eval {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (i : Fin (width f t)) (key : Fin k → Bool) :
    let rc : Fin (SupportPublicSource.rows f t) × Fin (SupportPublicSource.columns f t) :=
      finProdFinEquiv.symm i
    let rr := Fin.cast (rows_shape f t) rc.1
    let cc := Fin.cast (columns_shape f t) rc.2
    (templates f t i).map (BitSource.eval key) =
      publicQueryInput (V := (uniformSourceRegCSP f (fun _ => false)).graph.order)
        (D := (uniformSourceRegCSP f (fun _ => false)).graph.deg) (t := t)
        (uniformSourceRegCSP_degree f (fun _ => false))
        (decodedRow (uniformSourceRegCSP f (fun _ => false)).graph.order (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t rr).1 (decodedRow (uniformSourceRegCSP f (fun _ => false)).graph.order (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t rr).2.val
        (decodedColumn (uniformSourceRegCSP f (fun _ => false)).graph.order (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t cc) (SAT.CNF.encode (supportCNF f key)) := by
  simp only [templates,publicTemplate,queryTemplate_eval,supportTemplate_eval,publicQueryInput]

/-- Abstract flattening of value-preserving source coordinates. -/
theorem encode_reindex_of_queries (S B : BinaryCover) (M J K : Nat)
    (hM : B.rows=M) (hJ : B.columns=J) (hK : B.threshold=K) (hSB : S=B)
    (rowIndex : Fin M → Fin S.rows) (colIndex : Fin J → Fin S.columns)
    (hr : ∀ r, (rowIndex r).val=r.val) (hc : ∀ c, (colIndex c).val=c.val)
    (Q : Fin M → Fin J → Bool)
    (hQ : ∀ r c, Q r c = S.entry (rowIndex r) (colIndex c))
    (i : Fin (M*J)) :
    Q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
      FixedNormalizationSource.encode (BinaryCoverReindex.reindex B M J K hM hJ hK) i := by
  subst B
  subst M
  subst J
  subst K
  change Q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 =
    S.entry (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  rw [hQ]
  apply congrArg₂ S.entry
  · exact Fin.ext (hr _)
  · exact Fin.ext (hc _)

/-- The source's numerical dimensions agree with the publicly frozen ones. -/
theorem runtime_rows {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    SupportPublicSource.rows f t=(sourceCover (SAT.CNF.encode (supportCNF f key)) t).rows :=
  ((congrArg BinaryCover.rows (sourceCover_support_eq f key t)).trans
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).1).symm

theorem runtime_columns {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat) :
    SupportPublicSource.columns f t=(sourceCover (SAT.CNF.encode (supportCNF f key)) t).columns :=
  ((congrArg BinaryCover.columns (sourceCover_support_eq f key t)).trans
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).2.1).symm

/-- A runtime query at two public coordinates; its template remains key-independent. -/
def query_at {r k : Nat} (f : Circuit (1+r) k) (t : Nat) (key : Fin k → Bool)
    (row : Fin (SupportPublicSource.rows f t)) (col : Fin (SupportPublicSource.columns f t)) : Bool :=
  coverQuery t (publicQueryInput
    (V := (uniformSourceRegCSP f (fun _ => false)).graph.order)
    (D := (uniformSourceRegCSP f (fun _ => false)).graph.deg) (t := t)
    (uniformSourceRegCSP_degree f (fun _ => false))
    (decodedRow (uniformSourceRegCSP f (fun _ => false)).graph.order
      (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t (Fin.cast (rows_shape f t) row)).1
    (decodedRow (uniformSourceRegCSP f (fun _ => false)).graph.order
      (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t (Fin.cast (rows_shape f t) row)).2.val
    (decodedColumn (uniformSourceRegCSP f (fun _ => false)).graph.order
      (uniformSourceRegCSP f (fun _ => false)).graph.deg alphabet t (Fin.cast (columns_shape f t) col))
    (SAT.CNF.encode (supportCNF f key)))

theorem actual_order_ref {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    ((uniformGapGraph (SAT.CNF.encode (supportCNF f key))).preprocess family).graph.order =
      (uniformSourceRegCSP f (fun _ => false)).graph.order :=
  uniformSourceRegCSP_order_key_independent f key (fun _ => false)

theorem actual_degree_ref {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    ((uniformGapGraph (SAT.CNF.encode (supportCNF f key))).preprocess family).graph.deg =
      (uniformSourceRegCSP f (fun _ => false)).graph.deg :=
  (uniformSourceRegCSP_degree f key).trans (uniformSourceRegCSP_degree f (fun _ => false)).symm

def runtime_row_index {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat)
    (row : Fin (SupportPublicSource.rows f t)) :
    Fin (sourceCover (SAT.CNF.encode (supportCNF f key)) t).rows :=
  sourceRowIndex (SAT.CNF.encode (supportCNF f key)) t
    (V := (uniformSourceRegCSP f (fun _ => false)).graph.order)
    (D := (uniformSourceRegCSP f (fun _ => false)).graph.deg)
    (actual_order_ref f key) (actual_degree_ref f key) (Fin.cast (rows_shape f t) row)

def runtime_col_index {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) (t : Nat)
    (col : Fin (SupportPublicSource.columns f t)) :
    Fin (sourceCover (SAT.CNF.encode (supportCNF f key)) t).columns :=
  sourceColumnIndex (SAT.CNF.encode (supportCNF f key)) t
    (V := (uniformSourceRegCSP f (fun _ => false)).graph.order)
    (D := (uniformSourceRegCSP f (fun _ => false)).graph.deg)
    (actual_order_ref f key) (actual_degree_ref f key) (Fin.cast (columns_shape f t) col)

@[simp] theorem runtime_row_index_val {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool)
    (t : Nat) (row : Fin (SupportPublicSource.rows f t)) :
    (runtime_row_index f key t row).val=row.val := by
  exact (source_row_index_val (SAT.CNF.encode (supportCNF f key)) t
    (uniformSourceRegCSP f (fun _ => false)).graph.order
    (uniformSourceRegCSP f (fun _ => false)).graph.deg
    (actual_order_ref f key) (actual_degree_ref f key) (Fin.cast (rows_shape f t) row)).trans
    (Fin.val_cast (rows_shape f t) row)

@[simp] theorem runtime_col_index_val {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool)
    (t : Nat) (col : Fin (SupportPublicSource.columns f t)) :
    (runtime_col_index f key t col).val=col.val := by
  exact (source_col_index_val (SAT.CNF.encode (supportCNF f key)) t
    (uniformSourceRegCSP f (fun _ => false)).graph.order
    (uniformSourceRegCSP f (fun _ => false)).graph.deg
    (actual_order_ref f key) (actual_degree_ref f key) (Fin.cast (columns_shape f t) col)).trans
    (Fin.val_cast (columns_shape f t) col)


end NuSeal.Exploration.SupportIncidenceCircuit
#print axioms NuSeal.Exploration.SupportIncidenceCircuit.exists_query_circuits
