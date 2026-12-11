import Theoretical.Bounds.NativeWorkLowerBound
import Theoretical.Primitives.EncodedKEHybridLiteral

/-! Finite circuit certificates for a Boolean event on the two public ROM fields.
All inputs are symbolic bit wires and all probabilities are in the ideal experiment. -/
noncomputable section
namespace NuSeal.NativeCCA.PublicFields
open EncodedOracleDAG FiniteRealLaw EncodedKEHybrid PublicOracleWiring
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {p c ell t x : ℕ} {base : ClassicalOracleBackend.Primitive (p+1) c}
local notation "Sig" => Frontend.Sig base ell t

/-- For one fixed honest table the real decryption oracle is deterministic in each phase. -/
def fixedSem (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t))
    (dec : FrontendCodec.Cipher ell c t → Option Bool) : Semantics Sig
  | .inl op,a => FiniteRealLaw.pure (Frontend.publicReply base op (Interaction.answer o (Frontend.request op a)))
  | .inr _,a => FiniteRealLaw.pure (TableLogic.encodeReply (dec (FrontendCodec.decodeCipher a)))

private theorem eval_run (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t))
    (dec : FrontendCodec.Cipher ell c t → Option Bool) {w : ℕ} (pr : Program Sig x w)
    (input : Bits x) (seeds : List (Word ell)) :
    pr.eval (fixedSem o dec) input = FiniteRealLaw.pure (Frontend.run o (fun _ => dec) pr input seeds).1 := by
  induction pr with
  | inputs => rfl
  | const prev bit ih => simp only [Program.eval,Frontend.run,ih,law_map_pure]
  | nand prev a b ih => simp only [Program.eval,Frontend.run,ih,law_map_pure]
  | oracle prev op args en ih =>
    cases op <;> simp only [Program.eval,Frontend.run,ih,FiniteRealLaw.pure_bind]
    all_goals cases h : (Frontend.run o (fun _ => dec) prev input seeds).1 en <;>
      simp only [Bool.false_eq_true,↓reduceIte,fixedSem,law_map_pure,Function.comp_def]
    rfl

theorem run_outputs (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t))
    (dec : FrontendCodec.Cipher ell c t → Option Bool) {w : ℕ} (circ : Circuit Sig x w)
    (input : Bits x) (seeds : List (Word ell)) {out : Bits w}
    (h : circ.eval (fixedSem o dec) input = FiniteRealLaw.pure out) :
    (Frontend.run o (fun _ => dec) circ.program input seeds).1 ∘ circ.output = out := by
  classical
  rw [Circuit.eval,eval_run o dec _ input seeds,law_map_pure] at h
  by_contra hn
  have hh := congrArg (fun l : FiniteRealLaw (Bits w) => l.weight out) h
  simp [FiniteRealLaw.pure] at hh
  exact hn hh.symm

def packed {t} (j : Word t) (b : Bool) : Word (t+1) := Fin.append j (fun _ => b)

theorem packed_eq {j k : Word t} {b d : Bool} : packed j b = packed k d ↔ (j,b) = (k,d) := by
  constructor
  · intro h
    have hj : j = k := funext fun i => by simpa [packed] using congrFun h (i.castAdd 1)
    have hb : b = d := by simpa [packed] using congrFun h ((0 : Fin 1).natAdd t)
    rw [hj,hb]
  · rintro h
    cases h
    rfl

private def readField (x : ℕ) (op : Domain) (s : Word ell) :
    Circuit Sig x (replyWidth (ell*base.coins) t op) :=
  (advice x (args op s false)).comp (Circuit.oracle (σ := Sig) (Sum.inl op))

private def pairFields (x : ℕ) (s : Word ell) : Circuit Sig x (t+1) :=
  (readField x .confirm s).fanout (readField x .pad s)

private theorem read_eval (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t))
    (dec : FrontendCodec.Cipher ell c t → Option Bool) (op : Domain) (s : Word ell) (a : Bits x) :
    (readField (base := base) (t := t) x op s).eval (fixedSem o dec) a = FiniteRealLaw.pure
      (Frontend.publicReply base op (Interaction.answer o (PublicOracleRefinement.request op s false))) := by
  rw [readField,Circuit.eval_comp,advice_eval,FiniteRealLaw.pure_bind,Circuit.eval_oracle]
  change FiniteRealLaw.pure (Frontend.publicReply base op (Interaction.answer o (Frontend.request op (args op s false)))) = _
  rw [Frontend.request_args]

private theorem pair_eval (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t))
    (dec : FrontendCodec.Cipher ell c t → Option Bool) (s : Word ell) (a : Bits x) :
    (pairFields (base := base) (t := t) x s).eval (fixedSem o dec) a =
      FiniteRealLaw.pure (packed (o.confirm s) (o.pad s)) := by
  rw [pairFields,Circuit.eval_fanout,read_eval,FiniteRealLaw.pure_bind,read_eval,law_map_pure]
  rfl

private def compare (k : ℕ) : NandArithmetic.Circuit (1+(k+k)) 1 :=
  PriorityCircuit.equalWords ((0 : Fin 1).castAdd (k+k))
    (fun i : Fin k => (i.castAdd k).natAdd 1) (fun i : Fin k => (i.natAdd k).natAdd 1)

private theorem compare_eval {k : ℕ} (a b : Word k) :
    (compare k).eval (Fin.append (fun _ : Fin 1 => true) (Fin.append a b)) 0 = decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  rw [compare,PriorityCircuit.equalWords_true _ _ _ _ (by simp),decide_eq_true_eq]
  simp only [Function.comp_def,Fin.append_left,Fin.append_right]

private def oneRow (target : Fin (t+1) → Fin x) (s : Word ell) : Circuit Sig x 1 :=
  ((literal x true).fanout ((Circuit.select target).fanout (pairFields x s))).comp (Circuit.ofNand (compare (t+1)))

private theorem one_eval (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t)) (dec)
    (target : Fin (t+1) → Fin x) (s : Word ell) (a : Bits x) :
    (oneRow target s).eval (fixedSem o dec) a =
      FiniteRealLaw.pure (fun _ : Fin 1 => decide (a ∘ target = packed (o.confirm s) (o.pad s))) := by
  simp only [oneRow,Circuit.eval_comp,Circuit.eval_fanout,literal_eval,Circuit.eval_select,pair_eval,
    FiniteRealLaw.pure_bind,law_map_pure,Circuit.eval_ofNand]
  congr 1
  funext i
  rw [Fin.eq_zero i]
  exact compare_eval _ _

def rows (target : Fin (t+1) → Fin x) : List (Word ell) → Circuit Sig x 1
  | [] => literal x false
  | s :: rest => ((oneRow target s).fanout (rows target rest)).comp (Circuit.ofNand NandArithmetic.Circuit.or)

def event (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t)) (seeds : List (Word ell))
    (target : Word (t+1)) : Prop := ∃ s ∈ seeds, target = packed (o.confirm s) (o.pad s)

theorem rows_eval (o : Oracles (Word ell) (Frontend.Tape base ell) (Word t)) (dec)
    (target : Fin (t+1) → Fin x) (seeds : List (Word ell)) (a : Bits x) :
    (rows target seeds).eval (fixedSem o dec) a = FiniteRealLaw.pure (fun _ : Fin 1 => decide (event o seeds (a ∘ target))) := by
  classical
  induction seeds with
  | nil => simp [rows,event]
  | cons s tail ih =>
    simp only [rows,Circuit.eval_comp,Circuit.eval_fanout,one_eval,ih,FiniteRealLaw.pure_bind,law_map_pure,Circuit.eval_ofNand]
    congr 1
    funext i
    rw [NandArithmetic.Circuit.eval_or]
    change (decide (a ∘ target = packed (o.confirm s) (o.pad s)) || decide (event o tail (a ∘ target))) = _
    apply Bool.eq_iff_iff.mpr
    simp [event]

theorem rows_counts (target : Fin (t+1) → Fin x) (seeds : List (Word ell)) :
    ((rows (base := base) target seeds).program.constants = 1+seeds.length*(2*ell+3)) ∧
    ((rows (base := base) target seeds).program.gates = seeds.length*(7*(t+1)+3)) ∧
    ((rows (base := base) target seeds).program.calls = 2*seeds.length) := by
  induction seeds with
  | nil => simp [rows,literal,Program.constants,Program.gates,Program.calls]
  | cons s tail ih =>
    simp only [rows,oneRow,pairFields,readField,Circuit.constants_comp,Circuit.constants_fanout,advice_constants,
      Circuit.constants_oracle,Circuit.gates_comp,Circuit.gates_fanout,advice_gates,Circuit.gates_oracle,
      Circuit.calls_comp,Circuit.calls_fanout,advice_calls,Circuit.calls_oracle,ih.1,ih.2.1,ih.2.2,
      Circuit.ofNand,Program.constants_ofNand,Program.gates_ofNand,Program.calls_ofNand,List.length_cons]
    change _ ∧ _ + (compare (t+1)).gates + _ + NandArithmetic.Circuit.or.gates = _ ∧ _
    simp [literal,Circuit.select,Program.constants,Program.calls,Program.gates,compare,
      PriorityCircuit.gates_equalWords,arity,extra,Nat.add_mul]
    omega

end NuSeal.NativeCCA.PublicFields
