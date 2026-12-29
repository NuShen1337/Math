import Theoretical.Foundations.EffectiveCuts.RationalNumbers
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! # Uniform extraction of a signed integer from a rational input -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A : Type} [Alphabet A] {X : Oracle}

theorem floor_parts (x : ℚ) :
    ∃ p : ℕ × ℕ, (p.1:ℚ)-p.2 ≤ x ∧ x < (p.1:ℚ)-p.2+1 := by
  let t := ⌊x⌋
  refine ⟨(t.toNat,(-t).toNat),?_⟩
  have he : (t.toNat:ℚ)-(-t).toNat = t := by
    exact_mod_cast (show (t.toNat:ℤ)-(-t).toNat = t by omega)
  dsimp only
  rw [he]
  exact ⟨Int.floor_le x,Int.lt_floor_add_one x⟩

theorem Run.integer_parts {r : A → ℚ} (hr : Run X r) :
    ∃ p b : A → ℕ, Run X p ∧ Run X b ∧
      ∀ a (i : ℤ), r a = (i:ℚ) → (r a:ℝ) = (p a:ℝ)-(b a:ℝ) := by
  have hd : Run X (fun y : A × ℕ × ℕ => (y.2.1:ℚ)-y.2.2) :=
    Run.snd.left.toRat.qsub Run.snd.right.toRat
  have hh := (hd.qle (hr.comp Run.fst)).and ((hr.comp Run.fst).qlt (hd.qadd (.const 1)))
  obtain ⟨f,hf,he⟩ := hh.select (fun a => floor_parts (r a))
  refine ⟨_,_,hf.left,hf.right,fun a i hi => ?_⟩
  have h : ((f a).1:ℚ)-(f a).2 ≤ r a ∧ r a < ((f a).1:ℚ)-(f a).2+1 := he a
  rw [hi] at h
  have hz : ((f a).1:ℤ)-(f a).2 ≤ i ∧ i < ((f a).1:ℤ)-(f a).2+1 := by
    exact_mod_cast h
  rw [hi,Rat.cast_intCast]
  exact_mod_cast (show i = ((f a).1:ℤ)-(f a).2 by omega)

end BoundaryDomains.Effective
