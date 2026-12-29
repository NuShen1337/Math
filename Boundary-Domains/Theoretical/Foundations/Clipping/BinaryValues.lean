import Statement.Foundations.Clipping.UnionData
import Theoretical.Foundations.Tables.Amplification
import Theoretical.Foundations.Tables.Endpoints

/-! # A common multiple suffices to add two attained scores -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem split_fits {P : Table (V ⊕ W) d} (hp : Fits F (G ⊕g H).Adj z P) :
    Fits F G.Adj z (P ∘ Sum.inl) ∧ Fits F H.Adj z (P ∘ Sum.inr) := by
  exact ⟨⟨fun _ => hp.proj _,fun _ => hp.coeff _,
      fun _ _ he => hp.edge _ _ (SimpleGraph.sum_adj_inl.mpr he)⟩,
    ⟨fun _ => hp.proj _,fun _ => hp.coeff _,
      fun _ _ he => hp.edge _ _ (SimpleGraph.sum_adj_inr.mpr he)⟩⟩

theorem merge_fits {P : Table V d} {Q : Table W d} (hp : Fits F G.Adj z P)
    (hq : Fits F H.Adj z Q) : Fits F (G ⊕g H).Adj z (Sum.elim P Q) := by
  constructor
  · rintro (v|w)
    · exact hp.proj _
    · exact hq.proj _
  · rintro (v|w)
    · exact hp.coeff _
    · exact hq.coeff _
  · rintro (v|w) (a|b) h <;> simp at h
    · exact hp.edge _ _ h
    · exact hq.edge _ _ h

variable [Fintype V] [Fintype W]

theorem split_score (P : Table (V ⊕ W) d) :
    score P = score (P ∘ Sum.inl) + score (P ∘ Sum.inr) := by
  simp only [score,totalRank,Fintype.sum_sum_type,Nat.cast_add,add_div,Function.comp_apply]

theorem optimum_add (G : SimpleGraph V) (H : SimpleGraph W) (F : Coeff) (d : ℕ) (hz : 0 ≤ z) :
    optimum F (G ⊕g H).Adj d z = optimum F G.Adj d z + optimum F H.Adj d z := by
  apply le_antisymm
  · obtain ⟨P,hp,he⟩ := optimum_attained F (G ⊕g H).Adj d hz
    rw [← he,split_score]
    exact add_le_add (split_fits hp).1.le_optimum (split_fits hp).2.le_optimum
  · obtain ⟨P,hp,he⟩ := optimum_attained F G.Adj d hz
    obtain ⟨Q,hq,hf⟩ := optimum_attained F H.Adj d hz
    have h := (merge_fits hp hq).le_optimum
    rw [split_score] at h
    rw [← he,← hf]
    exact h

end BoundaryDomains.Clip
