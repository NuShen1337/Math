import Statement.Inverse.CounterCode.ComputeData

/-! # A primitive recursive test for a fully evaluated code -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ}
open Nat.Partrec Encodable
variable {c : Code}

theorem sim_prim (c : Code) : Primrec (simulate (n:=n) c) :=
  Code.primrec_evaln.comp
    ((Primrec.vector_head.pair (.const c)).pair (Primrec.encode.comp Primrec.vector_tail))

theorem test_prim (c : Code) : Primrec (running (n:=n) c) := by
  apply (Primrec.cond (Primrec.option_isSome.comp (sim_prim (n:=n) c))
    (Primrec.const 0) (Primrec.const 1)).of_eq
  intro v
  cases h : (simulate c v).isSome <;> simp [running,h]

theorem result_prim (c : Code) : Primrec (answer (n:=n) c) :=
  Primrec.option_getD.comp (sim_prim c) (Primrec.const 0)

theorem full_code (hf : Computable f) :
    ∃ c : Code, ∀ x, c.eval (encode x)=Part.some (f x) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp hf
  refine ⟨c,fun v => ?_⟩
  rw [hc]
  simp

theorem first_time (hc : ∀ x, c.eval (encode x)=Part.some (f x)) (x : Args n) :
    ∃ m : ℕ, (∀ j ≤ m, running c (j ::ᵥ x)=0 ↔ j=m) ∧ answer c (m ::ᵥ x)=f x := by
  have he : ∃ j, f x ∈ Code.evaln j c (encode x) :=
    Code.evaln_complete.mp (by rw [hc]; exact Part.mem_some _)
  let m := Nat.find he
  have hm : Code.evaln m c (encode x)=some (f x) := Nat.find_spec he
  refine ⟨m,fun j hj => ?_,by simp [answer,simulate,hm]⟩
  rcases hj.eq_or_lt with rfl|hlt
  · simp [running,simulate,hm]
  have hn : Code.evaln j c (encode x)=Option.none := by
    cases e : Code.evaln j c (encode x) with
    | none => rfl
    | some y =>
      have hz : y ∈ c.eval (encode x) := Code.evaln_sound (k:=j) e
      rw [hc,Part.mem_some_iff] at hz
      subst y
      exact (Nat.find_min he hlt e).elim
  simp [running,simulate,hn,hlt.ne]

end BoundaryDomains.Counter
