import Theoretical.Foundations.Retained.TrimCap
import Paper.Foundations.Saturation.Nonattainment

/-! # The original cliques and saturation for the graph of allowed answers -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem Arena.trimmed_partition (G : Arena m n) (hn : ∀ x, (G.allowed x).Nonempty) :
    HasPartition G.trimmed m := by
  refine ⟨fun u => u.val.1,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := hn x
    exact ⟨⟨(x,a),(G.vertex_iff _).mpr ha⟩,rfl⟩
  intro u v huv he
  exact ⟨fun h => huv (Subtype.ext (Option.some.inj h)),.inl (.inl he)⟩

theorem Arena.trimmed_saturation (G : Arena m n) (p : ℕ → Prop) (e : ℕ)
    (hc : ∀ x, (G.allowed x).Nonempty) (hy : p e → G.approaches)
    (hn : ¬p e → ∃ ε, 0 < ε ∧ G.sound ε) : Saturated G.trimmed m (p e) := by
  refine ⟨G.trimmed_partition hc,strict_le_soft _ _,G.trimmed_cap,?_,?_⟩
  · intro hh
    have hs := Arena.trimmed_strict (hy hh)
    exact ⟨hs,le_antisymm G.trimmed_cap (hs.ge.trans (strict_le_soft _ _))⟩
  · intro hh
    obtain ⟨ε,hε,ht⟩ := hn hh
    exact (Arena.trimmed_limited ht).trans_lt (sub_lt_self _ hε)

theorem Arena.trimmed_unattained (G : Arena m n)
    (hn : ∀ d, 0 < d → ∀ M : Strategy m n d, Measurement M → 0 < G.loss M)
    (hd : 0 < d) : optimum .complex G.trimmed.Adj d 0 < (m:ℝ) := by
  obtain ⟨U,hU,he⟩ := optimum_attained .complex G.trimmed.Adj d (le_refl 0)
  have hu := (Arena.pad_fits hU le_rfl).le_optimum.trans_lt (G.no_attainment hn hd)
  rw [Arena.pad_score U hd,he,Nat.cast_add,Nat.cast_one] at hu
  linarith

end BoundaryDomains.Saturation
