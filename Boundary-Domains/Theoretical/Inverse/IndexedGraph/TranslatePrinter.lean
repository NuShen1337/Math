import Theoretical.Inverse.IndexedGraph.IndexRestoration
import Theoretical.Inverse.IndexedGraph.InterpreterTime
import Theoretical.Inverse.WordPrinter.RowBody
import Theoretical.Inverse.PrintLanguage.RowComputable

/-! # Compiling a program number without running it on any graph input -/

namespace BoundaryDomains.Counter

open Effective Controller

theorem graph_template :
    ∃ P : Template, ∀ (e : ℕ) (L : ℕ → Graph), Prints e L →
      ∀ s : File, ∃ t n, Exec (P.body e) s t n ((graphWord (L (s 0))).flatMap letters) ∧
        t 0=s 0+1 ∧ t 1=0 ∧ delay (fun i => (L i).n) (s 0) (s 1) ≤ n := by
  obtain ⟨a,ha⟩ := preamble
  obtain ⟨q,hq⟩ := graph_execution
  obtain ⟨p,hp⟩ := row_body graphAt_run.order.computable (graph_computable graphAt_run)
  obtain ⟨b,hb⟩ := restore_index
  refine ⟨⟨a,.seq q p,b⟩,?_⟩
  intro e L h s
  obtain ⟨y,hy,he⟩ := h (s 0)
  obtain ⟨u,⟨k,hk⟩,u₀,u₁⟩ := ha e s
  rw [← u₀] at hy
  obtain ⟨m,v,⟨l,hl⟩,v₀,v₁,hm⟩ := hq u y hy
  obtain ⟨w,n,hn,w₀,w₁,hd⟩ := hp v
  obtain ⟨t,⟨r,hr⟩,t₀,t₁⟩ := hb w
  have hh := (graphAt_value hm).trans he
  rw [v₀,hh] at hn
  rw [v₀,v₁,u₁,u₀] at hd
  rw [u₀] at hh
  refine ⟨t,k+((l+n)+r),?_,?_,t₁.trans w₁,?_⟩
  · simpa only [Template.body,List.append_nil,List.nil_append] using hk.seq ((hl.seq hn).seq hr)
  · rw [t₀,w₀,v₀,u₀,resume,Nat.add_sub_cancel,Nat.unpair_pair,Nat.unpair_pair]
  · have h' := (delay_index (s 1) L hh).trans hd
    omega

end BoundaryDomains.Counter
