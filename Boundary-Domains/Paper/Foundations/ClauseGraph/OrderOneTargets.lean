import Theoretical.Foundations.ClauseGraph.ScalarSupport
import Theoretical.Foundations.ClauseGraph.AssignmentRead
import Statement.Foundations.ClauseGraph.OccurrenceCode
import Paper.Foundations.Packing.Commuting
import Paper.Foundations.Resources.Stability

/-! # At order one and cap one the optimum is the independence number -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest
open scoped Classical

theorem one_score {V : Type} [Fintype V] (G : SimpleGraph V) (F : Coeff)
    {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    optimum F G.Adj 1 z = G.indepNum := by
  obtain ⟨P,hp,hs⟩ := optimum_attained F G.Adj 1 hz
  obtain ⟨ht,he⟩ := scalar_support hp hu
  have h₁ : optimum F G.Adj 1 z ≤ (G.indepNum:ℝ) := by
    rw [← hs,he]
    exact_mod_cast ht.card_le_indepNum
  obtain ⟨s,h⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨Q,hq,_,heq⟩ := scalar_independent (E:=G.Adj)
    (fun _ _ e => e) Nat.one_pos F h.isIndepSet
  rw [h.card_eq] at heq
  exact le_antisymm h₁ (heq.ge.trans (hq.widen hz).le_optimum)

theorem one_cap {V : Type} [Fintype V] (G : SimpleGraph V) (F : Coeff)
    {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    capped F G.Adj 1 z = G.indepNum := by
  rw [← one_score G F hz hu]
  refine le_antisymm (capped_le Nat.one_pos ?_) (optimum_le_capped _ _ hz Nat.one_pos le_rfl)
  intro d hd h
  have he : d = 1 := by omega
  rw [he]

theorem thresholds (p : Formula) (F : Coeff) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    (graph p).n = 3*p.rows ∧
    optimum F (graph p).G.Adj 1 z ≤ p.rows ∧
    capped F (graph p).G.Adj 1 z ≤ p.rows ∧
    (satisfiable p ↔ p.rows ≤ optimum F (graph p).G.Adj 1 z) ∧
    (satisfiable p ↔ p.rows ≤ capped F (graph p).G.Adj 1 z) := by
  rw [one_score _ _ hz hu,one_cap _ _ hz hu]
  obtain ⟨hb,he⟩ := independence p
  have hl : ((graph p).G.indepNum:ℝ) ≤ p.rows := by exact_mod_cast hb
  have hh : satisfiable p ↔ (p.rows:ℝ) ≤ (graph p).G.indepNum := by exact_mod_cast he
  exact ⟨vertices p,hl,hl,hh,hh⟩

theorem order_query (p : Formula) {z : ℚ} (hz : 0 ≤ z) (hu : z < 1) :
    satisfiable p ↔ query (graph p,1,z,p.rows) := by
  have h := (thresholds p .complex (z:=z) (by exact_mod_cast hz)
    (by exact_mod_cast hu)).2.2.2.1
  simpa [query,hz,Graph.S] using h

end BoundaryDomains.ThreeCNF
