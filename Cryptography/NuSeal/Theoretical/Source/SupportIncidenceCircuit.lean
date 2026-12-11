import Theoretical.Source.SupportIncidenceQueries
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
attribute [local irreducible] Fintype.card
noncomputable section
namespace NuSeal.Exploration.SupportIncidenceCircuit
open Complexity NandArithmetic SupportRegCSPBridge SupportCNFBridge EncodedCover
open HolensteinBridge.TotalSource
local instance : NumEnc DinurAlpha := NumEnc.ofFintype DinurAlpha
/-- The checked query computes every genuine source entry at public coordinates. -/
theorem query_at_eq {r k : Nat} (f : Circuit (1+r) k) (t : Nat) (key : Fin k → Bool)
    (row : Fin (SupportPublicSource.rows f t)) (col : Fin (SupportPublicSource.columns f t)) :
    query_at f t key row col =
      (sourceCover (SAT.CNF.encode (supportCNF f key)) t).entry
        (runtime_row_index f key t row) (runtime_col_index f key t col) := by
  unfold query_at runtime_row_index runtime_col_index
  exact sourceCover_entry_query (SAT.CNF.encode (supportCNF f key)) t
    (uniformSourceRegCSP f (fun _ => false)).graph.order
    (uniformSourceRegCSP f (fun _ => false)).graph.deg
    (actual_order_ref f key) (actual_degree_ref f key)
    (uniformSourceRegCSP_degree f (fun _ => false))
    (Fin.cast (rows_shape f t) row) (Fin.cast (columns_shape f t) col)

/-- Every flat query bit is an entry of the actual runtime cover. -/
theorem query_eq_encode {r k : Nat} (f : Circuit (1+r) k) (t : Nat)
    (key : Fin k → Bool) (i : Fin (width f t)) :
    coverQuery t ((templates f t i).map (BitSource.eval key)) =
      FixedNormalizationSource.encode (SupportPublicSource.cover f key t) i := by
  have ht := congrArg (coverQuery t) (templates_eval f t i key)
  have hq := encode_reindex_of_queries
    (sourceCover (SAT.CNF.encode (supportCNF f key)) t) (SupportFixedCover.cover f key t)
    (SupportPublicSource.rows f t) (SupportPublicSource.columns f t) (SupportPublicSource.threshold f t)
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).1
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).2.1
    (SupportFixedCover.dimensions_key_independent f key (fun _ => false) t).2.2
    (sourceCover_support_eq f key t) (runtime_row_index f key t) (runtime_col_index f key t)
    (runtime_row_index_val f key t) (runtime_col_index_val f key t)
    (query_at f t key) (query_at_eq f t key) i
  apply ht.trans
  simpa only [query_at,SupportPublicSource.cover] using hq

/-- Actual all-output NAND circuits for the original support incidence map,
with a single polynomial fixed before every source circuit and runtime key. -/
theorem exists_circuits (t : Nat) :
    ∃ A d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      ∃ c : Circuit (k+1) (width f t),
        (∀ (input : Fin (k+1) → Bool) (i : Fin (width f t)), c.eval input i =
          FixedNormalizationSource.encode
            (SupportPublicSource.cover f (fun j => input j.castSucc) t) i) ∧
        c.gates≤A*(f.gates+f.wires+k+2)^d := by
  obtain ⟨A,d,h⟩ := exists_query_circuits t
  refine ⟨A,d,fun r k f => ?_⟩
  obtain ⟨c,he,hg⟩ := h r k f
  refine ⟨c,fun input i => (he input i).trans (query_eq_encode f t _ i),hg⟩

/-- Function-valued exact incidence interface for composition with the normalizer. -/
theorem exists_incidence_circuits (t : Nat) :
    ∃ A d : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k),
      ∃ c : Circuit (k+1) (width f t),
        (∀ input : Fin (k+1) → Bool, c.eval input =
          FixedNormalizationSource.encode
            (SupportPublicSource.cover f (fun j => input j.castSucc) t)) ∧
        c.gates≤A*(f.gates+f.wires+k+2)^d := by
  obtain ⟨A,d,h⟩ := exists_circuits t
  refine ⟨A,d,fun r k f => ?_⟩
  obtain ⟨c,he,hg⟩ := h r k f
  exact ⟨c,fun input => funext (he input),hg⟩

end NuSeal.Exploration.SupportIncidenceCircuit
#print axioms NuSeal.Exploration.SupportIncidenceCircuit.exists_query_circuits

#print axioms NuSeal.Exploration.SupportIncidenceCircuit.query_eq_encode
#print axioms NuSeal.Exploration.SupportIncidenceCircuit.exists_circuits

#print axioms NuSeal.Exploration.SupportIncidenceCircuit.exists_incidence_circuits
