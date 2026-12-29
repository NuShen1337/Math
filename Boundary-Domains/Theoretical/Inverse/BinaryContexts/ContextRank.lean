import Statement.Inverse.BinaryContexts.SignSystem
import Theoretical.Foundations.FiberWindow.CliqueSpan

/-! # The sharp score cap for an arbitrary family of answer lists -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}

theorem context_clique (h : Fits F D.graph.Adj z T) (c : C) :
    Fits F (fun a b => a≠b) z (D.row T c) := by
  refine ⟨fun _ => h.proj _,fun _ => h.coeff _,fun a b hab => h.edge _ _ ?_⟩
  refine Or.inl ⟨?_,rfl⟩
  intro he
  exact hab (eq_of_heq (Sigma.mk.inj_iff.mp he).2)

theorem context_rank (h : Fits F D.graph.Adj z T) (hz : 0 ≤ z) (c : C)
    (hb : Fintype.card (D.Answers c) ≤ b) (ht : ((b:ℝ)-1)*z < 1) :
    totalRank (D.row T c) ≤ d := by
  have hp := context_clique h c
  have hc : Saturation.Controlled univ (D.row T c) z :=
    ⟨fun i _ => hp.proj i,fun i _ j _ he => hp.edge i j he⟩
  have he : (((univ : Finset (D.Answers c)).card:ℝ)-1)*z < 1 := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr hb) (le_refl (1:ℝ)))
      hz).trans_lt ht
  obtain ⟨Q,_,_,hr,_⟩ := Flips.clique_span hc (F:=F) (fun i _ => hp.coeff i) hz he
  rw [totalRank,← hr]
  exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)

variable [Fintype C]

theorem context_total (T : Table D.Vertex d) :
    totalRank T = ∑ c, totalRank (D.row T c) := by
  exact Fintype.sum_sigma (fun u => (T u).rank)

theorem context_cap (h : Fits F D.graph.Adj z T) (hz : 0 ≤ z)
    (hb : ∀ c, Fintype.card (D.Answers c) ≤ b) (ht : ((b:ℝ)-1)*z < 1) :
    totalRank T ≤ Fintype.card C*d := by
  rw [context_total]
  have hs := sum_le_sum (s:=univ) fun c _ => context_rank h hz c (hb c) ht
  rwa [sum_const,card_univ,smul_eq_mul] at hs

theorem context_optimum (D : Questions C V) (F : Coeff) (hd : 0 < d)
    (hz : 0 ≤ z) (hb : ∀ c, Fintype.card (D.Answers c) ≤ b) (ht : ((b:ℝ)-1)*z < 1) :
    optimum F D.graph.Adj d z ≤ Fintype.card C := by
  obtain ⟨U,hU,he⟩ := optimum_attained F D.graph.Adj d hz
  rw [← he,score,div_le_iff₀ (by positivity)]
  exact_mod_cast context_cap hU hz hb ht

end BoundaryDomains.Binary
