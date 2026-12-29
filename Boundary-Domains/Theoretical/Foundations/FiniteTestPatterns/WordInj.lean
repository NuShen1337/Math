import Theoretical.Foundations.FiniteTestPatterns.HeaderNumbers

/-! # Every encoded presentation has a unique row and variable table -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

omit [Fintype I] [Fintype W] in
theorem BoundedList.row_identity (j : Fin p.count) : p.atRow j.val = j :=
  Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem BoundedList.headers {a b : BoundedList I W} (h : a.tape = b.tape) :
    a.count = b.count ∧ a.vars = b.vars := by
  have hn := a.read_count.symm.trans ((congrArg (fun t => unaryAt t 0) h).trans b.read_count)
  refine ⟨hn,?_⟩
  rw [← a.read_vars,h,hn,b.read_vars]

theorem list_injective : Function.Injective (BoundedList.tape (I := I) (W := W)) := by
  rintro ⟨n,m,hn,a,x,hx⟩ ⟨n',m',hn',b,y,hy⟩ h
  obtain ⟨h₁,h₂⟩ := BoundedList.headers h
  change n = n' at h₁
  change m = m' at h₂
  subst n' m'
  let u : BoundedList I W := ⟨n,m,hn,a,x,hx⟩
  let v : BoundedList I W := ⟨n,m,hn',b,y,hy⟩
  change u.tape = v.tape at h
  have ha : a = b := by
    funext j
    have he := u.at_rule j.val (b j)
    rw [u.row_identity j,h] at he
    apply he.mp
    apply (v.at_rule j.val (b j)).mpr
    rw [v.row_identity j]
  have hb : x = y := by
    funext j w
    have he := u.at_wire j.val w (y j w).isLt
    rw [u.row_identity j,h] at he
    apply Fin.ext
    apply he.mp
    apply (v.at_wire j.val w (y j w).isLt).mpr
    rw [v.row_identity j]
  subst b y
  rfl

end BoundaryDomains.Bounded
