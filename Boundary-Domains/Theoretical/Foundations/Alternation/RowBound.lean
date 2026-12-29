import Statement.Foundations.Alternation.GameTable
import Theoretical.Foundations.Reader.CliqueRank

/-! # The clique bound and its equality case for each separate question -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {P : Table (V × W) d}

theorem row_clique (hp : Fits F (game G H).Adj 0 P) (x : V) :
    Reader.Clique (fun y => P (x,y)) :=
  Reader.from_edges hp (fun y => (x,y)) (fun _ _ h => .inl ⟨rfl,h⟩)

variable [Fintype W]

theorem game_fits (hp : QuantumMap F G H P) : Fits F (game G H).Adj 0 P := by
  refine ⟨fun v => hp.proj _ _,fun v => hp.coeff _ _,?_⟩
  rintro ⟨x,y⟩ ⟨w,z⟩ (⟨hx,hy⟩|⟨hx,hy⟩)
  · change x = w at hx
    subst w
    exact norm_le_zero_iff.mpr (hp.orth _ _ _ hy)
  · exact norm_le_zero_iff.mpr (hp.edge _ _ hx _ _ hy)

theorem row_cap (hp : Fits F (game G H).Adj 0 P) (x : V) :
    totalRank (fun y => P (x,y)) ≤ d := by
  rw [← (row_clique hp x).rank_total]
  exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)

variable [Fintype V]

theorem game_total (P : Table (V × W) d) :
    totalRank P = ∑ x, totalRank (fun y => P (x,y)) :=
  Fintype.sum_prod_type (fun e => (P e).rank)

theorem game_cap (hp : Fits F (game G H).Adj 0 P) :
    totalRank P ≤ Fintype.card V * d := by
  rw [game_total]
  simpa using sum_le_sum (s := univ) (fun x _ => row_cap hp x)

theorem game_complete (hp : Fits F (game G H).Adj 0 P) :
    QuantumMap F G H P ↔ Fintype.card V * d ≤ totalRank P := by
  rw [game_total]
  constructor
  · intro hm
    have hx (x : V) : totalRank (fun y => P (x,y)) = d :=
      (row_clique hp x).full_iff.mpr (hm.complete x)
    simp [hx]
  intro ht
  refine ⟨fun x y => hp.proj _,fun x y => hp.coeff _,?_,
    fun x => (row_clique hp x).orth,
    fun x x' e _ _ h => hp.strictEdge (.inr ⟨e,h⟩)⟩
  intro x
  apply (row_clique hp x).full_iff.mp
  by_contra h
  have hl := sum_lt_sum (s := univ) (fun y _ => row_cap hp y)
    ⟨x,mem_univ x,lt_of_le_of_ne (row_cap hp x) h⟩
  rw [sum_const,card_univ,smul_eq_mul] at hl
  exact hl.not_ge ht

theorem game_threshold (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hd : 0 < d) :
    (∃ P : Table (V × W) d, QuantumMap F G H P) ↔
      (Fintype.card V:ℝ) ≤ optimum F (game G H).Adj d 0 := by
  have hc (P : Table (V × W) d) : (Fintype.card V:ℝ) ≤ score P ↔
      Fintype.card V * d ≤ totalRank P := by
    rw [score, le_div_iff₀ (by positivity)]
    norm_cast
  constructor
  · rintro ⟨P,hp⟩
    have hf := game_fits hp
    exact ((hc P).mpr ((game_complete hf).mp hp)).trans hf.le_optimum
  · intro ht
    obtain ⟨P,hp,he⟩ := optimum_attained F (game G H).Adj d le_rfl
    exact ⟨P,(game_complete hp).mpr ((hc P).mp (ht.trans_eq he.symm))⟩

end BoundaryDomains.Flips
