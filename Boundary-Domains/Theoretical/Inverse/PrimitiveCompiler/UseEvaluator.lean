import Theoretical.Inverse.PrimitiveCompiler.OrdinaryComputable
import Theoretical.Inverse.PrimitiveCompiler.ReachSearch

/-! # A finite counter program for every total computable function -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}

theorem of_computable (hf : Computable f) : Implements f := by
  intro r a ha
  obtain ⟨c,hc⟩ := full_code hf
  obtain ⟨p,hp⟩ := of_primrec (test_prim c) _ _ (below_extend ha)
  obtain ⟨q,hq⟩ := of_primrec (result_prim c) _ _ (below_extend ha)
  refine ⟨search r p q,fun s x hx => ?_⟩
  obtain ⟨m,hm,he⟩ := first_time hc x
  obtain ⟨u,hu,hk,hr⟩ := search_time ha hx hp hm
  obtain ⟨v,hv,hh,hy⟩ := hq _ _ (load_extend (hx.keep ha hk) hr)
  obtain ⟨t,ht,hi,ho⟩ := returning v (Nat.lt_succ_self r)
  exact ⟨t,hu.seq (hv.seq ht),(hk.trans (hh.weaken (by omega))).trans hi,
    ho.trans (hy.trans he)⟩

end BoundaryDomains.Counter
