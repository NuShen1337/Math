import Theoretical.Machines.SAT.SATProgramRankVerifierTMModel
import Theoretical.Rank.NondeterministicTimeModel
import Theoretical.Machines.SAT.SATGeneratedDecisionTime
import Theoretical.Rank.RankNondeterministicTime

namespace NPOracle.SATProgramRankNondeterministic

open Turing SATQueryCertificate

noncomputable section

abbrev Stack (G : Generator) := SATProgramRankVerifierTM.Stack G
abbrev Alphabet (G : Generator) := SATProgramRankVerifierTM.Alphabet G
abbrev Register (G : Generator) := SATProgramRankVerifierTM.Register G
abbrev Label (G : Generator) := Option (SATProgramRankVerifierTM.Label G)
abbrev Cfg (G : Generator) := TM2.Cfg (Alphabet G) (Label G) (Register G)
abbrev Code (G : Generator) := TM2.Stmt (Alphabet G) (Label G) (Register G)

def lift (G : Generator) : SATProgramRankVerifierTM.Code G → Code G
  | .push k f q => .push k f (lift G q)
  | .peek k f q => .peek k f (lift G q)
  | .pop k f q => .pop k f (lift G q)
  | .load f q => .load f (lift G q)
  | .branch f yes no => .branch f (lift G yes) (lift G no)
  | .goto f => .goto fun r => some (f r)
  | .halt => .halt

def instructions (G : Generator) (choice : Option Bool) : Label G → Code G
  | some l => lift G (SATProgramRankVerifierTM.instructions G l)
  | none => match choice with
    | some b => .push (.inl (.source true)) (fun _ => b) (.goto fun _ => none)
    | none => .goto fun _ => some (SATProgramRankVerifierTM.machine G).main

def embed (G : Generator) (c : SATProgramRankVerifierTM.Cfg G) : Cfg G := ⟨c.l.map some,c.var,c.stk⟩

def guessing (G : Generator) (raw witness : List Bool) : Cfg G :=
  ⟨some none,.inl none,SATProgramRankVerifierTM.saved G raw witness⟩

def base (G : Generator) : FinTM2 :=
  letI : Fintype (Stack G) := (SATProgramRankVerifierTM.machine G).kFin
  letI : Fintype (SATProgramRankVerifierTM.Label G) := (SATProgramRankVerifierTM.machine G).ΛFin
  letI : Fintype (Register G) := (SATProgramRankVerifierTM.machine G).σFin
  { K := Stack G, k₀ := .inl (.source false), k₁ := .inl (.source false), Γ := Alphabet G,
    Λ := Label G, main := none, σ := Register G, initialState := .inl none, Γk₀Fin := inferInstanceAs (Fintype Bool),
    m := instructions G none }

@[instance_reducible] private def historyWork (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (k : SATProgramHistoryCallTM.Stack G) : Fintype (SATProgramHistoryCallTM.Alphabet G k) := by
  rcases k with (k|((k|k)|k))
  · cases k <;> rename_i j <;> cases j <;> infer_instance
  · cases k <;> infer_instance
  · exact (SATGeneratedDecisionTM.deterministic G work).workAlphabets k
  · infer_instance

@[instance_reducible] private def rawSignsWork (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (k : SATProgramRawSignsTM.Stack G) : Fintype (SATProgramRawSignsTM.Alphabet G k) := by
  rcases k with (((k|k)|((k|k)|k))|k)
  · cases k <;> infer_instance
  · infer_instance
  · infer_instance
  · exact historyWork G work k
  · infer_instance
  · cases k <;> infer_instance

@[instance_reducible] private def rowsWork (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (k : SATProgramCertifyRowsTM.Stack G) : Fintype (SATProgramCertifyRowsTM.Alphabet G k) := by
  rcases k with ((k|k)|k)
  · exact historyWork G work k
  · infer_instance
  · cases k <;> infer_instance

@[instance_reducible] private def workFiniteness (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k))
    (k : Stack G) : Fintype (Alphabet G k) := by
  rcases k with (k|(((k|k)|(k|k))|(k|k)))
  · infer_instance
  · cases k <;> infer_instance
  · cases k <;> infer_instance
  · cases k <;> infer_instance
  · exact (RankNondeterministic.machine false).workAlphabets k
  · exact rawSignsWork G work k
  · exact rowsWork G work k

def machine (G : Generator) (work : ∀ k : G.machine.K, Fintype (G.machine.Γ k)) : NondeterministicTime.Machine where
  base := base G
  workAlphabets := workFiniteness G work
  inputAlphabet := Equiv.refl Bool
  Choice := Option Bool
  choiceFinite := inferInstance
  instructions := instructions G
  accept := SATProgramRankVerifierTM.verdict

end

end NPOracle.SATProgramRankNondeterministic
