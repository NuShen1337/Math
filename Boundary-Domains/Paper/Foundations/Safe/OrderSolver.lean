import Theoretical.Foundations.Safe.RoundedDyadic
import Paper.Foundations.Padded.FourCopies
import Paper.Foundations.FiniteTest.CapQuery

/-! # Separating halting at the prescribed dyadic window -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples} {e D : ℕ}

theorem Separated.four_order (h : Separated F) (e : ℕ) : 0 < ((F.table e).copies 4).n := by
  have hp := (h.witness e).size_pos
  rw [Fintype.card_fin] at hp
  change 0 < 4 * (F.table e).n
  exact Nat.mul_pos (by decide) hp

theorem Separated.four_test (h : Separated F) (hd : 0 < D)
    (he : ((F.table e).copies 4).a - 1 ≤ capped .complex ((F.table e).copies 4).G.Adj D
      (standardWindow ((F.table e).copies 4).n)) :
    Halt e ↔ 4*(F.m e:ℚ) - 3/2 ≤ cap ((F.table e).copies 4,D,
      standardWindow ((F.table e).copies 4).n) := by
  let n := 4*(F.table e).n
  have hw := standard_pos n
  have hs : 16*(Fintype.card (Fin (F.table e).n):ℝ) * (standardWindow n:ℝ) ≤ 1 := by
    rw [Fintype.card_fin]
    exact standard_four _
  rw [← Rat.cast_le (K:=ℝ),cap_eq _ hd (standard_pos ((F.table e).copies 4).n).le]
  push_cast
  change Halt e ↔ 4*(F.m e:ℝ)-3/2 ≤
    capped .complex ((F.table e).copies 4).G.Adj D (standardWindow n)
  unfold Graph.a Graph.copies at he
  rw [label_soft,label_capped] at he
  rw [Graph.copies,label_capped]
  exact (h.witness e).four hd (Rat.cast_nonneg.mpr hw.le) hs he

end BoundaryDomains.Effective
