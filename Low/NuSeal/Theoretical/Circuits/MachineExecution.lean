import MathlibImports

/-! # Exact deterministic step counts without an assumed clock

This generic bridge identifies finite traces with iteration of the actual step
function. A terminal result determines both its output and its exact first halt
count, allowing concrete TM2 leaf clocks to be derived from execution proofs.
-/
namespace NuSeal.MachineExecution
variable {S : Type*} (step : S → Option S)

def run (n : Nat) (s : S) : Option S := (fun o => o.bind step)^[n] (some s)

inductive Runs : Nat → S → S → Prop
  | refl (s : S) : Runs 0 s s
  | next {s u v : S} {n : Nat} : step s = some u → Runs n u v → Runs (n+1) s v

@[simp] theorem iterate_none (n : Nat) : (fun o => o.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply, Option.bind_none] using ih

@[simp] theorem run_zero (s : S) : run step 0 s = some s := rfl

theorem run_succ (n : Nat) (s : S) :
    run step (n+1) s = (step s).bind (run step n) := by
  unfold run
  rw [Function.iterate_succ_apply]
  change (fun o => o.bind step)^[n] (step s) = _
  cases h : step s with
  | none => simpa only [Option.bind_none] using iterate_none step n
  | some u => rfl

theorem runs_iff (n : Nat) (s t : S) : Runs step n s t ↔ run step n s = some t := by
  induction n generalizing s t with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · intro h; have he := Option.some.inj h; subst t; exact .refl s
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | next hs ht => rw [run_succ, hs]; exact (ih _ _).mp ht
    · intro h
      rw [run_succ] at h
      cases hs : step s with
      | none => simp [hs] at h
      | some u =>
        rw [hs] at h
        exact .next hs ((ih u t).mpr h)

theorem Runs.terminal_unique {s u v : S} {a b : Nat}
    (hx : Runs step a s u) (hy : Runs step b s v)
    (hu : step u = none) (hv : step v = none) : a=b ∧ u=v := by
  induction hx generalizing b v with
  | refl =>
    cases hy with
    | refl => exact ⟨rfl,rfl⟩
    | next h _ => simp [hu] at h
  | @next s w u n hs h ih =>
    cases hy with
    | refl => simp [hv] at hs
    | @next _ w' _ n' hs' h' =>
      have he : w=w' := Option.some.inj (hs.symm.trans hs')
      subst w'
      obtain ⟨hn,he⟩ := ih h' hu hv
      exact ⟨congrArg Nat.succ hn,he⟩

theorem run_terminal_unique {s u v : S} {a b : Nat}
    (hx : run step a s = some u) (hy : run step b s = some v)
    (hu : step u = none) (hv : step v = none) : a=b ∧ u=v :=
  ((runs_iff step a s u).mpr hx).terminal_unique step
    ((runs_iff step b s v).mpr hy) hu hv

end NuSeal.MachineExecution
