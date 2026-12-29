import Paper.Foundations.FiberWindow.AlternationLimit
import Paper.Foundations.Chains.Pairing
import Paper.Foundations.Packing.Commuting
import Paper.Foundations.GroupGraphs.JoinGraph

/-! # The two-unit alternation gap on the signed system of the unit graph -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

theorem independent_upper [Fintype V] (G : SimpleGraph V) :
    (G.indepNum:ℝ) ≤ strict .complex G.Adj := by
  have he : ∀ u v, G.Adj u v ↔ G.Adj u v ∨ G.Adj v u :=
    fun _ _ => ⟨Or.inl,fun h => h.elim id SimpleGraph.Adj.symm⟩
  obtain ⟨P,hp,_,hs⟩ := (commuting_exact he one_pos .complex).1
  exact hs.symm.le.trans (hp.le_envelope one_pos)

theorem labelled_projective [Fintype V] (G : SimpleGraph V) (F : Coeff) (d : ℕ) :
    projective F (rules (Fintype.card V)) (output (labelGraph G)) d =
      2*optimum F G.Adj d 0 := by
  let X := labelGraph G
  have he : optimum F (encoded X).Adj d 0 = optimum F X.Adj d 0 :=
    (exact_embedding X).2.2.2.2.2.2.2.2 F d
  change optimum F (conflict (rules _) (output X)).Adj d 0 = _ at he
  change projective F (rules _) (output X) d = _
  rw [projective,(endpoint_bits X).1,(endpoint_bits X).2,ite_eq_left rfl,add_zero]
  exact congrArg (fun x : ℝ => 2*x) (he.trans (label_optimum F G d))

theorem join_alternation [Fintype V] (H : SimpleGraph V) (B : ℕ) (hb : 3 ≤ B)
    (h : let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
         ∀ F, (∀ d, 0 < d → optimum F G.Adj d 0 = (B:ℝ)-1) ∧
           strict F G.Adj = (B:ℝ)-1 ∧ soft F G.Adj = (B:ℝ)) :
    let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
    let n := Fintype.card (V ⊕ Fin (B-1))
    let g := output (labelGraph G)
    alternation (rules n) g = 2*B-2 ∧
    ∀ F, (∀ d, 0 < d → projective F (rules n) g d = 2*(B:ℝ)-2) ∧
      projectedAlt F (rules n) g = 2*(B:ℝ)-2 ∧ approximateAlt F (rules n) g = 2*(B:ℝ) := by
  let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
  have hi : G.indepNum = B-1 := by
    have hu := independent_upper G
    have hs : strict .complex G.Adj = ((B-1:ℕ):ℝ) :=
      (h .complex).2.1.trans (by rw [Nat.cast_sub (by omega),Nat.cast_one])
    rw [hs] at hu
    exact le_antisymm (by exact_mod_cast hu) (independent_side H (B-1))
  obtain ⟨hn,hv⟩ := label_values G
  refine ⟨(classical_clock (labelGraph G)).trans ?_,fun F => ?_⟩
  · rw [hn,hi,Nat.mul_sub,Nat.mul_one]
  · obtain ⟨hp,ha⟩ := signed_endpoints (labelGraph G) F
    obtain ⟨hr,hs⟩ := hv F
    obtain ⟨hd,ht,hw⟩ := h F
    refine ⟨fun d h₁ => (labelled_projective G F d).trans ?_,hp.trans ?_,ha.trans ?_⟩
    · rw [hd d h₁]
      ring
    · rw [hr,ht]
      ring
    · rw [hs,hw]

open Compiler

theorem signed_gap :
    ∃ p : RootTable.Test RootTable.unitCopies 2 718 → Row (RootTable.Register 2 718),
    ∃ H : SimpleGraph (GlobalGraph p),
      let B := globalQuota p
      let G := graphJoin H (⊥ : SimpleGraph (Fin (B-1)))
      let n := Fintype.card (GlobalGraph p ⊕ Fin (B-1))
      let g := output (labelGraph G)
      3 ≤ B ∧ G.Connected ∧ n = 12*B-1 ∧
      Fintype.card (Slot n) = 2*n + Nat.clog 2 n + 2 ∧ Acyclic (rules n) ∧
      delta g = 0 ∧ alternation (rules n) g = 2*B-2 ∧
      ∀ F, (∀ d, 0 < d → projective F (rules n) g d = 2*(B:ℝ)-2) ∧
        projectedAlt F (rules n) g = 2*(B:ℝ)-2 ∧ approximateAlt F (rules n) g = 2*(B:ℝ) := by
  obtain ⟨p,H,hb,hc,hn,hw⟩ := RootTable.unit_graph
  refine ⟨p,H,hb,hc,hn,slot_count _,acyclic _,?_,join_alternation H _ hb ?_⟩
  · rw [delta,(endpoint_bits _).1,(endpoint_bits _).2]
    simp
  · exact fun F => ⟨(hw F).1,(hw F).2.2⟩

end BoundaryDomains.Flips
