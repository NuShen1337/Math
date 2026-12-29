import Theoretical.Foundations.FiniteTestLoops.LoopBind

/-! # Arithmetic on bounded registers -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type} {S : Frame A} {T : Frame B} {U : Frame C}
  {x y n z : A → ℕ} {p q : A → Prop} {f : B → A} {g : C → B}

theorem Quick.add (hx : Quick S x) (hy : Quick S y) : Quick S (fun a => x a + y a) :=
  Quick.gate .add hx hy

theorem Quick.sub (hx : Quick S x) (hy : Quick S y) : Quick S (fun a => x a - y a) :=
  Quick.gate .sub hx hy

theorem Quick.mul (hx : Quick S x) (hy : Quick S y) : Quick S (fun a => x a * y a) :=
  Quick.gate .mul hx hy

theorem Quick.div (hx : Quick S x) (hy : Quick S y) : Quick S (fun a => x a / y a) :=
  Quick.gate .quot hx hy

theorem Quick.mod (hx : Quick S x) (hy : Quick S y) : Quick S (fun a => x a % y a) :=
  Quick.gate .rem hx hy

theorem Quick.succ (hx : Quick S x) : Quick S (fun a => x a + 1) :=
  hx.add (.const 1)

theorem Quick.width (hx : Quick S x) : Quick S (fun a => (x a).size) :=
  Quick.gate .width hx (.const 0)

theorem Quick.eq (hx : Quick S x) (hy : Quick S y) : Test S (fun a => x a = y a) := by
  apply (Quick.gate .same hx hy).ext
  intro a
  by_cases h : x a = y a <;> simp [Op.apply,marker,h]

theorem Quick.lt (hx : Quick S x) (hy : Quick S y) : Test S (fun a => x a < y a) := by
  apply (Quick.gate .lt hx hy).ext
  intro a
  by_cases h : x a < y a <;> simp [Op.apply,marker,h]

theorem Quick.bit (hx : Quick S x) (hy : Quick S y) :
    Test S (fun a => (x a).testBit (y a)) := by
  apply (Quick.gate .bit hx hy).ext
  intro a
  rw [Op.apply,marker]
  cases Nat.testBit (x a) (y a) <;> simp

theorem Quick.input (hx : Quick S x) : Test S (fun a => (S a).atBit (x a)) := by
  apply hx.read.ext
  intro a
  rw [marker]
  cases (S a).atBit (x a) <;> simp

end BoundaryDomains.Bounded
