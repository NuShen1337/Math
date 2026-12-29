import Theoretical.Foundations.Oracle.BasicRun

/-! # Natural number operations in the relative calculus -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : A → ℕ}

theorem Run.nadd (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a + v a) := by
  exact Run.prim Primrec.nat_add hu hv

theorem Run.nsub (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a - v a) := by
  exact Run.prim Primrec.nat_sub hu hv

theorem Run.nmul (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a * v a) := by
  exact Run.prim Primrec.nat_mul hu hv

theorem Run.ndiv (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a / v a) := by
  exact Run.prim Primrec.nat_div hu hv

theorem Run.nmod (hu : Run X u) (hv : Run X v) :
    Run X (fun a => u a % v a) := by
  exact Run.prim Primrec.nat_mod hu hv

theorem Run.nmin (hu : Run X u) (hv : Run X v) :
    Run X (fun a => min (u a) (v a)) := by
  exact Run.prim Primrec.nat_min hu hv

theorem Run.nmax (hu : Run X u) (hv : Run X v) :
    Run X (fun a => max (u a) (v a)) := by
  exact Run.prim Primrec.nat_max hu hv

theorem Run.npair (hu : Run X u) (hv : Run X v) :
    Run X (fun a => Nat.pair (u a) (v a)) := by
  exact Run.prim Primrec₂.natPair hu hv

theorem Run.unpair (hu : Run X u) : Run X (fun a => Nat.unpair (u a)) := by
  have h : Run X Nat.unpair := ⟨_root_.id, .of_computable Computable.id, fun _ => rfl⟩
  exact h.comp hu

theorem Run.succ (hu : Run X u) : Run X (fun a => (u a).succ) := by
  exact hu.nadd (.const 1)

theorem Run.nle (hu : Run X u) (hv : Run X v) :
    Computes X (fun a => u a ≤ v a) := by
  have h : Primrec₂ (fun i j : ℕ => if i ≤ j then 0 else (1 : ℕ)) :=
    Primrec.ite Primrec.nat_le (.const _) (.const _)
  refine (Run.prim h hu hv).ext (fun a => ?_)
  simp [flag]

theorem Run.nlt (hu : Run X u) (hv : Run X v) :
    Computes X (fun a => u a < v a) := by
  exact hu.succ.nle hv

theorem Run.neqNat (hu : Run X u) (hv : Run X v) :
    Computes X (fun a => u a = v a) := by
  have h : Primrec₂ (fun i j : ℕ => if i = j then 0 else (1 : ℕ)) :=
    Primrec.ite Primrec.eq (.const _) (.const _)
  refine (Run.prim h hu hv).ext (fun a => ?_)
  simp [flag]

end BoundaryDomains.Effective
