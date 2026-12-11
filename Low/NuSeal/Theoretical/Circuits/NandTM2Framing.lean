import Theoretical.Circuits.NandTM2Computable

/-!
# Fixed literal framing by a genuine finite-control Boolean TM2

The caller provides ordinary raw bits only. The fixed header and suffix are
compiled into finitely many labels. Every literal bit costs one transition;
raw bits are parked and restored one cell per transition. The original NAND
interpreter is embedded by renaming labels, without changing any tape action.

The compiled literals are measured in the machine's control description. This
is a fixed-circuit/nonuniform interface, not a uniform source-language compiler.
-/
namespace NuSeal.NandTM2Framing
open Turing
open NandTM2 (Stack Register tapes)

inductive Label (h p : Nat) where
  | park | restore
  | header (i : Fin (h + 1))
  | suffix (i : Fin (p + 1))
  | interp (l : NandTM2.Label)
  deriving DecidableEq, Fintype

abbrev Stmt (h p : Nat) := TM2.Stmt (fun _ : Stack => Bool) (Label h p) Register
abbrev Cfg (h p : Nat) := TM2.Cfg (fun _ : Stack => Bool) (Label h p) Register

def cfg {h p : Nat} (l : Option (Label h p)) (a b c d e f : List Bool) : Cfg h p :=
  ⟨l, none, tapes a b c d e f⟩

def jump {h p : Nat} (l : Label h p) : Stmt h p :=
  .load (fun _ => none) (.goto (fun _ => l))

/-- Rename only finite control labels; callbacks retain their original finite inputs. -/
def liftStmt {h p : Nat} : NandTM2.Stmt → Stmt h p
  | .push k f q => .push k f (liftStmt q)
  | .peek k f q => .peek k f (liftStmt q)
  | .pop k f q => .pop k f (liftStmt q)
  | .load f q => .load f (liftStmt q)
  | .branch f q r => .branch f (liftStmt q) (liftStmt r)
  | .goto f => .goto (fun v => .interp (f v))
  | .halt => .halt

def liftCfg {h p : Nat} (s : NandTM2.Cfg) : Cfg h p :=
  ⟨s.l.map .interp, s.var, s.stk⟩

@[simp] theorem lift_stepAux {h p : Nat} (q : NandTM2.Stmt) (v : Register)
    (s : Stack → List Bool) :
    TM2.stepAux (liftStmt (h := h) (p := p) q) v s =
      liftCfg (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => exact ih _ _
  | peek k f q ih => exact ih _ _
  | pop k f q ih => exact ih _ _
  | load f q ih => exact ih _ _
  | branch f q r iq ir => cases hf : f v <;> simp [liftStmt, hf, iq, ir]
  | goto f => rfl
  | halt => rfl

/-- The finite index selects one fixed literal bit, never a whole tape. -/
def program (header suffix : List Bool) : Label header.length suffix.length →
    Stmt header.length suffix.length
  | .park => .pop .input (fun _ b => b) (.branch Option.isSome
      (.push .zipper (fun b => b.getD false) (jump .park))
      (jump (.suffix (Fin.last suffix.length))))
  | .restore => .pop .zipper (fun _ b => b) (.branch Option.isSome
      (.push .input (fun b => b.getD false) (jump .restore))
      (jump (.header (Fin.last header.length))))
  | .header i => Fin.cases (jump (.interp .loadCount))
      (fun j => .push .input (fun _ => header[j]) (jump (.header j.castSucc))) i
  | .suffix i => Fin.cases (jump .restore)
      (fun j => .push .input (fun _ => suffix[j]) (jump (.suffix j.castSucc))) i
  | .interp l => liftStmt (NandTM2.program l)

def machine (header suffix : List Bool) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Label header.length suffix.length
  main := .park
  σ := Register
  initialState := none
  m := program header suffix

instance machine_alphabet_finite (header suffix : List Bool) (k : (machine header suffix).K) :
    Fintype ((machine header suffix).Γ k) := inferInstanceAs (Fintype Bool)

abbrev step (header suffix : List Bool) := TM2.step (program header suffix)

def run (header suffix : List Bool) (n : Nat) (s : Cfg header.length suffix.length) :
    Option (Cfg header.length suffix.length) :=
  (fun q => q.bind (step header suffix))^[n] (some s)

@[simp] theorem run_zero (header suffix : List Bool) (s : Cfg header.length suffix.length) :
    run header suffix 0 s = some s := rfl

theorem run_prepend {header suffix : List Bool} {s t u : Cfg header.length suffix.length} {n : Nat}
    (h : step header suffix s = some t) (ht : run header suffix n t = some u) :
    run header suffix (n + 1) s = some u := by
  unfold run
  rw [Function.iterate_succ_apply]
  change (fun q => q.bind (step header suffix))^[n] (step header suffix s) = some u
  rw [h]
  exact ht

theorem run_trans {header suffix : List Bool} {s t u : Cfg header.length suffix.length} {a b : Nat}
    (h : run header suffix a s = some t) (ht : run header suffix b t = some u) :
    run header suffix (a + b) s = some u := by
  unfold run
  rw [Nat.add_comm a b, Function.iterate_add_apply]
  change (fun q => q.bind (step header suffix))^[b] (run header suffix a s) = some u
  rw [h]
  exact ht

@[simp] theorem lift_step (header suffix : List Bool) (s : NandTM2.Cfg) :
    step header suffix (liftCfg s) = (NandTM2.step s).map liftCfg := by
  rcases s with ⟨l, v, s⟩
  cases l <;> simp [step, liftCfg, program, NandTM2.step]

theorem lift_run (header suffix : List Bool) (n : Nat) (s : NandTM2.Cfg) :
    run header suffix n (liftCfg s) = (NandTM2.run n s).map liftCfg := by
  have hi : ∀ q : Option NandTM2.Cfg,
      (fun q => q.bind (step header suffix))^[n] (q.map liftCfg) =
      ((fun q => q.bind NandTM2.step)^[n] q).map liftCfg := by
    induction n with
    | zero => intro q; rfl
    | succ n ih =>
      intro q
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have he : (q.map liftCfg).bind (step header suffix) = (q.bind NandTM2.step).map liftCfg := by
        cases q <;> simp
      rw [he, ih]
  exact hi (some s)

theorem init_eq (header suffix bits : List Bool) :
    initList (machine header suffix) bits = cfg (some .park) bits [] [] [] [] [] := by
  unfold initList machine cfg
  congr 1
  funext k; cases k <;> rfl

theorem halt_eq (header suffix bits : List Bool) :
    haltList (machine header suffix) bits = cfg none [] [] [] [] [] bits := by
  unfold haltList machine cfg
  congr 1
  funext k; cases k <;> rfl

end NuSeal.NandTM2Framing
