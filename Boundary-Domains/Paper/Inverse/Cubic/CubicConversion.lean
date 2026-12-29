import Paper.Inverse.Cubic.PathExpansion
import Paper.Inverse.Cubic.PortCompletion
import Theoretical.Inverse.Joining.JoinedWide
import Theoretical.Inverse.Joining.JoinedDegree
import Theoretical.Inverse.Joining.JoinedConnected
import Theoretical.Inverse.Joining.JoinedTransfer
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Connected cubic conversion at every physical order over the same field -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V]

theorem cubic_girth (hc : G.Connected) (hd : G.IsRegularOfDegree 3)
    (hr : (r:ℕ∞) ≤ G.egirth) : r ≤ G.girth := by
  have hn : ¬G.IsAcyclic := by
    intro ha
    obtain ⟨x⟩ := hc.nonempty
    obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hd x]; decide)
    have : Nontrivial V := ⟨x,y,e.ne⟩
    obtain ⟨v,hv⟩ := IsTree.exists_vert_degree_one_of_nontrivial (G:=G) ⟨hc,ha⟩
    rw [hd v] at hv
    contradiction
  exact ENat.toNat_le_toNat hr (egirth_eq_top.not.mpr hn)

theorem cubic_conversion (G : SimpleGraph V) (hr : 3 ≤ r) :
    ∃ (Y : Type) (_ : Fintype Y) (X : SimpleGraph Y) (J : ℕ) (B ρ : ℝ),
      X.Connected ∧ X.IsRegularOfDegree 3 ∧ r ≤ X.girth ∧
      WindowTransfer G X J B ρ ∧
      ∀ (F : Coeff) (d : ℕ), 0 < d →
        optimum F X.Adj d 0 = J + optimum F G.Adj d 0 := by
  obtain ⟨W,fw,H,k,b,s,hc,hd,hg,ht⟩ := path_expansion G (show 0 < r by omega)
  obtain ⟨M,hj,he,hp,hz,_⟩ := port_completion hr
  have hn : 0 < portSize r := by unfold portSize; omega
  have h₁ := join_connected (port (portSize r)) hc hj
  have h₂ := joined_degree (withPairs M) (port (portSize r)) hd hp
  have h₃ := cubic_girth h₁ h₂ (join_wide _ hg he)
  have h₄ := compose_window ht (ports_transfer H M hn hz)
  refine ⟨Completion H (Site (portSize r)),inferInstance,_,_,_,_,h₁,h₂,h₃,h₄,?_⟩
  intro F d h
  exact (window_value h₄ F h).trans (add_comm _ _)

end BoundaryDomains.Cubic
