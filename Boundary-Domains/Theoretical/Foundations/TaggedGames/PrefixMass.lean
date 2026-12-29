import Statement.Foundations.TaggedGames.QuestionPrefixes
import Statement.Foundations.TaggedGames.TaggedTest

/-! # Counting the independent question tags and the ignored bits -/

noncomputable section
namespace BoundaryDomains.Effective

open Saturation Finset
open scoped Classical

variable {m n a b p q r : ℕ} {G : Arena m n} {U : Arena a p} {V : Arena b q}

theorem prefix_count {ι : Type} (tag : Fin m → ι) (i : ι)
    (e : Fin m ≃ Bool × Fin a × Fin r) (bit : Bool) (j : Fin a)
    (h : ∀ x, tag x = i ↔ (e x).1 = bit ∧ (e x).2.1 = j) :
    (∑ x, if tag x = i then (1:ℝ) else 0) = (r:ℝ) := by
  let f := fun x : Bool × Fin a × Fin r => if x.1 = bit ∧ x.2.1 = j then (1:ℝ) else 0
  rw [Fintype.sum_equiv e _ f (fun x => by simp only [f,h])]
  simp only [f,Fintype.sum_prod_type]
  cases bit <;> simp [ite_and,apply_ite Finset.card]

theorem prefix_mass {ι : Type} (hg : uniformQuestions G) (hu : uniformQuestions U)
    (tag : Fin m → ι) (label : Fin a → ι) (e : Fin m ≃ Bool × Fin a × Fin r)
    (bit : Bool) (h : ∀ x i, tag x = label i ↔ (e x).1 = bit ∧ (e x).2.1 = i)
    (i j : Fin a) : branchWeight G tag (label i) (label j) = (U.weight i j:ℝ)/4 := by
  have hc : m = 2 * (a * r) := by simpa using Fintype.card_congr e
  have hr : 0 < r := Nat.pos_of_ne_zero (by
    intro hz
    have hp := G.questions
    rw [hc,hz,mul_zero,mul_zero] at hp
    exact lt_irrefl _ hp)
  have ha := U.questions
  have hw : branchWeight G tag (label i) (label j) =
      (∑ x, if tag x = label i then (1:ℝ) else 0) *
      (∑ y, if tag y = label j then (1:ℝ) else 0) / ((m:ℝ) * m) := by
    unfold uniformQuestions at hg
    conv_rhs => rw [Finset.sum_mul]
    simp only [branchWeight,hg,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,
      Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : tag x = label i <;> by_cases hy : tag y = label j <;> simp [hx,hy]
  rw [hw,prefix_count _ _ e bit i (fun x => h x i),
    prefix_count _ _ e bit j (fun x => h x j),hu]
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_natCast,hc,Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp
  ring

theorem PrefixTest.tagged (P : PrefixTest G U V) : Nonempty (TaggedTest G U V) := by
  let : Nonempty (Fin p) := ⟨⟨0,U.answers⟩⟩
  let : Nonempty (Fin q) := ⟨⟨0,V.answers⟩⟩
  exact ⟨{
     tag := P.tag
     first := Function.invFun P.baseLabel
     second := Function.invFun P.reducedLabel
     packFirst := P.baseLabel
     packSecond := P.reducedLabel
     first_inv := Function.leftInverse_invFun P.baseLabel.injective
     second_inv := Function.leftInverse_invFun P.reducedLabel.injective
     weightFirst := prefix_mass P.game P.base P.tag Sum.inl P.left false P.zero
     weightSecond := prefix_mass P.game P.reduced P.tag Sum.inr P.right true P.one
     rule := P.routing }⟩

end BoundaryDomains.Effective
