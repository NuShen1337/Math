import Theoretical.Hierarchy.Advice.ThreeBlockTimeModel
import Theoretical.Machines.SAT.SATUniformMatrixTM

namespace NPOracle.SATUniformMatrixTM

open Turing SATQueryCertificate ThreeBlockTime

noncomputable section

variable (G R : Generator) (coins calls : Polynomial Nat)

def input : Fin 4 → Stack G R
  | 0 => .inl (report G R .word)
  | 1 => .inl (.inl (.inr (.inl (.shift,.source))))
  | 2 => .inl (.inl (SATBlockMatrixTM.port G R .witnesses))
  | _ => .inl (.inl (SATBlockMatrixTM.port G R .candidate))

private theorem binary (i : Fin 4) : Alphabet G R (input G R i) = Bool := by fin_cases i <;> rfl

private theorem outside (i : Fin 4) (nz : i ≠ 0) :
    ¬ ∃ j, (preparePhase G R coins calls).slot j = input G R i := by
  rintro ⟨j,e⟩
  change route G R j = _ at e
  rcases j with (b | (k | j))
  · cases b <;> fin_cases i <;> first | exact nz rfl | cases e
  · fin_cases i <;> cases e
  · fin_cases i <;> first | exact nz rfl | fin_cases j <;> cases e

private theorem reads (word a b c : List Bool) (i : Fin 4) :
    (start G R coins calls word a b c).stk (input G R i) =
      cast (congrArg List (binary G R i).symm) (strings word a b c i) := by
  let p := preparePhase G R coins calls
  let M := UnaryScheduleTM.machine (sizes G coins calls)
  let t := seed G R a b c
  by_cases h : i = 0
  · subst i
    have actual := StackPhaseLink.place_here p (prepare_inj G R coins calls) t (initList M word).stk (.inl false)
    exact actual.trans (BitMachineCompose.init_at M word)
  · have same := StackPhaseLink.place_other p t (initList M word).stk _ (outside G R coins calls i h)
    refine same.trans ?_
    fin_cases i <;> first | rfl | exact False.elim (h rfl)

private theorem blank (word a b c : List Bool) (k : Stack G R) (no : ¬ ∃ i, input G R i = k) :
    (start G R coins calls word a b c).stk k = [] := by
  let p := preparePhase G R coins calls
  let M := UnaryScheduleTM.machine (sizes G coins calls)
  let t := seed G R a b c
  by_cases hit : ∃ j, p.slot j = k
  · obtain ⟨j,rfl⟩ := hit
    have diff : j ≠ M.k₀ := by rintro rfl; exact no ⟨0,rfl⟩
    have actual := StackPhaseLink.place_here p (prepare_inj G R coins calls) t (initList M word).stk j
    rw [BitMachineCompose.init_else M word diff] at actual
    refine actual.trans ?_
    rcases j with (b | (k | i))
    · cases b <;> rfl
    · rfl
    · fin_cases i <;> rfl
  · refine (StackPhaseLink.place_other p t (initList M word).stk k hit).trans ?_
    rcases k with (((((a | (b | u)) | d) | e) | k) | k)
    · rfl
    · rcases b with ((((k | (k | u)) | u) | k) | k)
      · rfl
      · cases k <;> first | rfl | exact False.elim (no ⟨3,rfl⟩)
      all_goals rfl
    · rfl
    · rfl
    · rcases e with (⟨p,k⟩|u)
      · cases p <;> cases k <;> first | rfl | exact False.elim (no ⟨1,rfl⟩) | exact False.elim (no ⟨2,rfl⟩)
      · rfl
    · rfl
    · rfl

def verifier : Verifier where
  tm := machine G R coins calls
  port := input G R
  distinct := by intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | cases e
  binary := binary G R
  output := rfl
  load w a b c := (start G R coins calls w a b c).stk
  reads := reads G R coins calls
  blank := blank G R coins calls

theorem verifier_run (word a b c : List Bool) (bit : Bool) :
    (verifier G R coins calls).runs (timeBound G R coins calls) word a b c bit ↔
      returns G R coins calls word a b c bit := Iff.rfl

end

end NPOracle.SATUniformMatrixTM
