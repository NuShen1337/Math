import Statement.Inverse.CounterCode.MachineData
import Mathlib.Computability.Partrec

/-! # Primitive recursive evaluation of one finite instruction -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {Q : Type} [Fintype Q] [Primcodable Q] (C : Machine Q (Fin k))

theorem active_rec : Primrec C.active := by
  exact Primrec.fst.pair (Primrec.eq.decide.comp (Primrec.fin_app.comp .snd
    ((Primrec.dom_finite C.ask).comp .fst)) (.const 0))

theorem register_rec : Primrec (fun v : State Q (Fin k) => (C.step v).2) := by
  apply Primrec.fin_curry.mpr
  let rising (b : Q × Bool) := match C.motion b with
    | .inc => true
    | _ => false
  let falling (b : Q × Bool) := match C.motion b with
    | .dec => true
    | _ => false
  have h0 : Primrec (fun v : State Q (Fin k) × Fin k => v.1.2 v.2) :=
    Primrec.fin_app.comp (Primrec.snd.comp .fst) .snd
  have hb : Primrec (fun v : State Q (Fin k) × Fin k => C.active v.1) :=
    (active_rec C).comp .fst
  refine (Primrec.cond (Primrec.eq.decide.comp .snd
    ((Primrec.dom_finite C.ask).comp (Primrec.fst.comp .fst)))
    (Primrec.cond ((Primrec.dom_finite rising).comp hb)
      (Primrec.nat_add.comp h0 (.const 1))
      (Primrec.cond ((Primrec.dom_finite falling).comp hb)
        (Primrec.nat_sub.comp h0 (.const 1)) h0)) h0).of_eq ?_
  rintro ⟨v,i⟩
  cases hm : C.motion (C.active v) <;> by_cases he : i=C.ask v.1 <;>
    simp [Machine.step,hm,he,rising,falling,Motion.perform]

theorem step_rec : Primrec C.step := by
  exact ((Primrec.dom_finite C.target).comp (active_rec C)).pair (register_rec C)

theorem state_rec : Primrec C.state := by
  refine (Primrec.nat_iterate (h:=fun _ => C.step)
    Primrec.id (Primrec.const (C.state 0)) ((step_rec C).comp Primrec.snd).to₂).of_eq ?_
  intro i
  change C.step^[i] (C.state 0) = C.state i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,Machine.state]

end BoundaryDomains.Counter
