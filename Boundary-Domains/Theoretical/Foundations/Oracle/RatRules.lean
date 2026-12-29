import Theoretical.Foundations.Oracle.RatArray
import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Field operations, comparison and integer powers -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℚ}

theorem Run.qinv (hu : Run X u) : Run X (fun a => (u a)⁻¹) := by
  have h : Run X (fun p : A × ℚ => u p.1) := hu.comp Run.fst
  have hs : Run X (fun p : A × ℚ => p.2) := Run.snd
  refine Run.of_graph (((h.qeq (.const 0)).and (hs.qeq (.const 0))).or
    ((h.qmul hs).qeq (.const 1))) ?_
  intro a q
  by_cases he : u a = 0
  · simp [he,eq_comm]
  · simp [he]
    constructor
    · intro e
      calc
        (u a)⁻¹ = (u a)⁻¹ * (u a * q) := by rw [e,mul_one]
        _ = q := by rw [← mul_assoc,inv_mul_cancel₀ he,one_mul]
    · rintro rfl
      exact mul_inv_cancel₀ he

theorem Run.qdiv (hu : Run X u) (hv : Run X v) : Run X (fun a => u a / v a) := by
  exact (hu.qmul hv.qinv).ext (fun _ => (div_eq_mul_inv _ _).symm)

theorem Run.qpow {k : A → ℕ} (hu : Run X u) (hk : Run X k) :
    Run X (fun a => u a ^ k a) := by
  refine hk.loop (T:=fun a n => u a ^ n)
    (step:=fun z => z.2.2 * u z.1) ?_ ?_ (fun a n => pow_succ _ _)
  · exact (Run.const 1).ext (by simp)
  · exact Run.snd.right.qmul (hu.comp Run.fst)

theorem Run.qabs (hu : Run X u) : Run X (fun a => |u a|) := by
  apply ((hu.qlt (.const 0)).ite hu.qneg hu).ext
  intro a
  by_cases h : u a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem Run.qmax (hu : Run X u) (hv : Run X v) : Run X (fun a => max (u a) (v a)) := by
  exact ((hu.qle hv).ite hv hu).ext (fun _ => (max_def _ _).symm)

theorem Run.qmin (hu : Run X u) (hv : Run X v) : Run X (fun a => min (u a) (v a)) := by
  exact ((hu.qle hv).ite hu hv).ext (fun _ => (min_def _ _).symm)

end BoundaryDomains.Effective
