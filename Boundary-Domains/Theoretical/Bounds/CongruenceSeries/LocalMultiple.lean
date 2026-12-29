import Theoretical.Bounds.CongruenceSeries.LocalizedField

/-! # Matrix arithmetic modulo a principal ideal -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem minus_multiple (h : multiple p k x) : multiple p k (-x) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨-a,ha.neg,by rw [mul_neg]⟩

theorem ModZero.add (h : ModZero p k M) (g : ModZero p k C) : ModZero p k (M+C) := by
  intro i j
  obtain ⟨a,ha,he⟩ := h i j
  obtain ⟨b,hb,hf⟩ := g i j
  exact ⟨a+b,ha.add hb,by simp [he,hf]⟩

theorem ModZero.sub (h : ModZero p k M) (g : ModZero p k C) : ModZero p k (M-C) := by
  intro i j
  obtain ⟨a,ha,he⟩ := h i j
  obtain ⟨b,hb,hf⟩ := g i j
  exact ⟨a-b,ha.add (minus_multiple hb),by simp [he,hf]⟩

theorem ModZero.star (h : ModZero p k M) : ModZero p k Mᴴ := by
  intro i j
  obtain ⟨a,ha,he⟩ := h j i
  exact ⟨a,ha,by simp [he]⟩

theorem mod_sum [Fintype I] {Z : I → Square s} (h : ∀ i, ModZero p k (Z i)) :
    ModZero p k (∑ i, Z i) := by
  intro i j
  choose x hx he using fun l => h l i j
  exact ⟨∑ l, x l,multiple_sum hx,by simp only [Matrix.sum_apply,he,Complex.ofReal_sum]⟩

theorem ModZero.mul (h : ModZero p k M) (g : ModZero p k C) : ModZero p k (M*C) := by
  intro i j
  choose x hx he using fun l => h i l
  choose y hy hg using fun l => g l j
  exact ⟨∑ l, x l*y l,multiple_sum (fun l => (hx l).mul (hy l).local),
    by simp only [Matrix.mul_apply,he,hg,Complex.ofReal_sum,Complex.ofReal_mul]⟩

end BoundaryDomains.Bounds.Capacity
