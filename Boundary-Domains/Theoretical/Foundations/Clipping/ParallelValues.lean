import Statement.Foundations.Clipping.UnionData
import Theoretical.Foundations.Tables.Endpoints

/-! # Independent copies at the same order, including the empty union -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem repeat_fits {P : Table V d} (hp : Fits F G.Adj z P) (k : ℕ) :
    Fits F (repeatGraph G k).Adj z (fun v => P v.2) :=
  ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun _ _ h => hp.edge _ _ h.2⟩

theorem restrict_fits {P : Table (Fin k × V) d} (hp : Fits F (repeatGraph G k).Adj z P)
    (i : Fin k) : Fits F G.Adj z (fun v => P (i,v)) :=
  ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun _ _ h => hp.edge _ _ ⟨rfl,h⟩⟩

variable [Fintype V]

theorem sum_score (P : Table (Fin k × V) d) :
    score P = ∑ i, score (fun v => P (i,v)) := by
  simp only [score,totalRank,Fintype.sum_prod_type,Nat.cast_sum,sum_div]

theorem repeat_score (P : Table V d) (k : ℕ) :
    score (fun v : Fin k × V => P v.2) = k * score P := by
  rw [sum_score]
  simp

theorem optimum_repeat (G : SimpleGraph V) (k : ℕ) (F : Coeff) (d : ℕ) (hz : 0 ≤ z) :
    optimum F (repeatGraph G k).Adj d z = k * optimum F G.Adj d z := by
  apply le_antisymm
  · obtain ⟨P,hp,he⟩ := optimum_attained F (repeatGraph G k).Adj d hz
    rw [← he,sum_score]
    exact (sum_le_sum (s := univ) (fun i _ => (restrict_fits hp i).le_optimum)).trans_eq
      (by simp)
  · obtain ⟨P,hp,he⟩ := optimum_attained F G.Adj d hz
    rw [← he,← repeat_score]
    exact (repeat_fits hp k).le_optimum

end BoundaryDomains.Clip
