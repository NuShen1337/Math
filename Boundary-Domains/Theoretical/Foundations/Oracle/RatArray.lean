import Theoretical.Foundations.Oracle.AtomLogic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Rational realizers via unreduced fractions -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℚ} {i j k : A → ℕ}

theorem Run.fraction_read : Run X fraction := by
  exact ⟨_root_.id, .of_computable Computable.id, fun _ => rfl⟩

theorem Run.frac (hi : Run X i) (hj : Run X j) (hk : Run X k)
    (h : ∀ a, 0 < k a) :
    Run X (fun a => ((i a : ℚ) - j a) / (k a : ℚ)) := by
  apply (Run.fraction_read.comp (hi.pair (hj.pair (hk.nsub (.const 1))))).ext
  intro a
  dsimp [fraction]
  have he : ((k a - 1 : ℕ) : ℚ) + 1 = k a := by
    have h' := h a
    exact_mod_cast (show k a - 1 + 1 = k a by omega)
  rw [he]

theorem Run.toRat (hi : Run X i) : Run X (fun a => (i a : ℚ)) := by
  exact (hi.frac (.const 0) (.const 1) (by simp)).ext (by simp)

theorem Run.qbinary {w : ℚ → ℚ → B}
    (hu : Run X u) (hv : Run X v)
    (h : Run X (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => w (fraction z.1) (fraction z.2))) :
    Run X (fun a => w (u a) (v a)) := by
  have hw : Run X (fun z : ℚ × ℚ => w z.1 z.2) := h
  exact hw.comp (hu.pair hv)

theorem Run.qadd (hu : Run X u) (hv : Run X v) : Run X (fun a => u a + v a) := by
  refine hu.qbinary (w:=fun a b => a+b) hv ?_
  have h1 : Run X (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.1) := Run.fst
  have h2 : Run X (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.2) := Run.snd
  have h3 := h1.right.right.succ
  have h4 := h2.right.right.succ
  apply (((h1.left.nmul h4).nadd (h2.left.nmul h3)).frac
    ((h1.right.left.nmul h4).nadd (h2.right.left.nmul h3)) (h3.nmul h4)
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).ext
  intro z
  dsimp [fraction]
  push_cast
  field_simp
  ring

theorem Run.qneg (hu : Run X u) : Run X (fun a => -u a) := by
  have h : Run X (fun q : ℚ => -q) := by
    change Run X (fun z : ℕ × ℕ × ℕ => -fraction z)
    apply (Run.fraction_read.comp (Run.snd.left.pair (Run.fst.pair Run.snd.right))).ext
    intro a
    dsimp [fraction]
    rw [← neg_div, neg_sub]
  exact h.comp hu

theorem Run.qsub (hu : Run X u) (hv : Run X v) : Run X (fun a => u a - v a) := by
  exact (hu.qadd hv.qneg).ext (fun a => (sub_eq_add_neg _ _).symm)

theorem Run.qmul (hu : Run X u) (hv : Run X v) : Run X (fun a => u a * v a) := by
  refine hu.qbinary (w:=fun a b => a*b) hv ?_
  have h1 : Run X (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.1) := Run.fst
  have h2 : Run X (fun z : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ => z.2) := Run.snd
  apply (((h1.left.nmul h2.left).nadd (h1.right.left.nmul h2.right.left)).frac
    ((h1.right.left.nmul h2.left).nadd (h2.right.left.nmul h1.left))
    (h1.right.right.succ.nmul h2.right.right.succ)
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).ext
  intro z
  dsimp [fraction]
  push_cast
  field_simp
  ring

theorem Run.qle (hu : Run X u) (hv : Run X v) : Computes X (fun a => u a ≤ v a) := by
  have h : Computes X (fun q : ℚ => q ≤ 0) := by
    change Computes X (fun z : ℕ × ℕ × ℕ => fraction z ≤ 0)
    apply (Run.fst.nle Run.snd.left).ext
    intro z
    rw [fraction, div_le_iff₀ (by positivity), zero_mul, sub_nonpos]
    simp
  exact (h.comp (hu.qsub hv)).ext (fun _ => sub_nonpos)

theorem Run.qlt (hu : Run X u) (hv : Run X v) : Computes X (fun a => u a < v a) := by
  exact (hv.qle hu).not.ext (fun _ => not_le)

theorem Run.qeq (hu : Run X u) (hv : Run X v) : Computes X (fun a => u a = v a) := by
  exact ((hu.qle hv).and (hv.qle hu)).ext (fun _ => le_antisymm_iff.symm)

end BoundaryDomains.Effective
