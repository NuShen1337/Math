import Theoretical.Machines.SAT.SATProgramAllFieldsSetup
import Theoretical.Machines.SAT.SATProgramFieldMonotoneTime
import Theoretical.Machines.Core.StackClearTM
import Theoretical.Machines.Core.StackRunSize

namespace NPOracle.SATProgramAllFieldsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

def selectedClock (G : Generator) (L : Nat) : Nat := 2^(SATProgramFieldMonotoneTM.fieldExponent G).eval L

def localRespects (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries) : Prop :=
  ∀ p q : History i, LocalLE I.signs.graph i p q → ProgramRank.system G I i p → ProgramRank.system G I i q

theorem header_info {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header) :
    header.queries = I.queries ∧ ThresholdEncoding.readSigns I.queries header.signs = I.signs ∧
    I.queries ≤ raw.length ∧ header.circuits.length ≤ raw.length := by
  have size := (RankHeaderTM.read_header_success headed).2
  have qsmall : header.queries ≤ raw.length := by omega
  have source : header.circuits.length ≤ raw.length := by
    unfold RankHeaderTM.readHeader at headed
    cases read : ThresholdEncoding.readUnary raw with
    | none => simp [read] at headed
    | some pair =>
      obtain ⟨n,rest⟩ := pair
      have len := ThresholdEncoding.readUnary_length read
      by_cases fit : 2*(n*n) ≤ rest.length
      · simp [read,fit] at headed
        subst header
        change (rest.drop (2*(n*n))).length ≤ raw.length
        rw [List.length_drop]
        omega
      · simp [read,fit] at headed
  unfold ProgramRank.readInstance at parsed
  simp only [headed,bind,Option.bind_some] at parsed
  cases fields : ActualRankEncoding.readFields (fun _ : Fin header.queries => ProgramRank.readProgram) header.circuits with
  | none => simp [fields] at parsed
  | some pair =>
    obtain ⟨programs,suffix⟩ := pair
    cases out : ActualRankEncoding.readCircuit header.queries suffix with
    | none => simp [fields,out] at parsed
    | some pair =>
      obtain ⟨output,threshold⟩ := pair
      simp [fields,out] at parsed
      subst I
      exact ⟨rfl,rfl,qsmall,source⟩

private theorem clear_injective (G : Generator) : Function.Injective (clearPhase G).slot := by
  intro a b h
  cases h
  rfl

private theorem initial_size (G : Generator) (raw p n : List Bool) (i L : Nat)
    (fits : raw.length ≤ L) (hi : i ≤ L) (hp : p.length = i) (hn : n.length = i)
    (k : LocalStack G) : ((SATProgramFieldMonotoneTM.start G raw i p n).stk k).length ≤ L := by
  rcases k with ((k|k)|u)
  · obtain ⟨b,lane⟩ := k
    cases b <;> cases lane <;>
      simp [SATProgramFieldMonotoneTM.start,SATProgramFieldMonotoneTM.ready,SATProgramFieldMonotoneTM.bank,
        SATProgramFieldMonotoneTM.pairBank,hi,hp,hn]
  · rcases k with (k|k)
    · cases k with
      | source j =>
        cases j <;> simp [SATProgramFieldMonotoneTM.start,SATProgramFieldMonotoneTM.ready,SATProgramFieldMonotoneTM.bank,
          SATProgramFieldMonotoneTM.pairBank,SATProgramHistoryCallTM.saved,SATProgramHistoryCallTM.bank,fits,hi]
      | _ => exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem at_verdict (G : Generator) (s : Bank G) (c : SATProgramFieldMonotoneTM.Cfg G) (stop : c.l = none) :
    TM2.step (instructions G) (StackPhaseLink.image (fieldPhase G) s c) =
      some (if SATProgramFieldMonotoneTM.accepted c then
        StackPhaseLink.image (clearPhase G) s (StackClearTM.ready (workSlots G) 0 c.stk)
      else done G (StackPhaseLink.place (fieldPhase G) s c.stk) false) := by
  obtain ⟨l,r,t⟩ := c
  change l = none at stop
  subst l
  rcases r with (r|r)
  · rfl
  · cases r with
    | none => rfl
    | some b => cases b <;> rfl

private theorem erasure (G : Generator) (raw pos neg : List Bool) (i remaining : Nat)
    (c : SATProgramFieldMonotoneTM.Cfg G) :
    StackPhaseLink.image (clearPhase G) (bank G raw pos neg i remaining) (StackClearTM.final (workSlots G) c.stk) =
      ⟨some (control G .advance),(clearPhase G).save false,bank G raw pos neg i remaining⟩ := by
  have all (k : LocalStack G) : k ∈ workSlots G := by
    let : Fintype (LocalStack G) := (SATProgramFieldMonotoneTM.machine G).kFin
    simp [workSlots]
    exact Finset.mem_univ _
  have tapes := StackPhaseLink.place_agrees (clearPhase G) (clear_injective G) (bank G raw pos neg i remaining)
    (bank G raw pos neg i remaining) (StackClearTM.final (workSlots G) c.stk).stk
    (fun k => by
      change [] = (StackClearTM.final (workSlots G) c.stk).stk k
      simp [StackClearTM.final,StackClearTM.erased,all]) (fun _ _ => rfl)
  unfold StackPhaseLink.image
  rw [tapes]
  rfl

private theorem increment (G : Generator) (raw pos neg : List Bool) (i remaining : Nat) :
    TM2.step (instructions G) ⟨some (control G .advance),(clearPhase G).save false,bank G raw pos neg i (remaining+1)⟩ =
      some (ready G raw pos neg (i+1) remaining) := by
  simp [TM2.step,TM2.stepAux,control,instructions,ready,arityCounter,bank,List.replicate_succ]
  funext k
  rcases k with ((k|b)|k)
  · cases k <;> first
    | rfl
    | rename_i b; cases b <;> simp [Function.update,bank,List.replicate_succ]
  · cases b <;> simp [Function.update,bank]
  · simp [Function.update,bank]

private theorem clean_and_increment (G : Generator) (raw pos neg p n : List Bool) (i remaining L F : Nat)
    (fits : raw.length ≤ L) (hi : i ≤ L) (hp : p.length = i) (hn : n.length = i)
    (c : SATProgramFieldMonotoneTM.Cfg G)
    (ran : Nonempty (EvalsToInTime (SATProgramFieldMonotoneTM.machine G).step (SATProgramFieldMonotoneTM.start G raw i p n)
      (some c) F)) :
    Runs G (StackPhaseLink.image (clearPhase G) (bank G raw pos neg i (remaining+1)) (StackClearTM.ready (workSlots G) 0 c.stk))
      (ready G raw pos neg (i+1) remaining)
      ((workSlots G).length * (L+F*StackRunSize.machineBound (SATProgramFieldMonotoneTM.machine G)+1)+1+1) := by
  let size := L+F*StackRunSize.machineBound (SATProgramFieldMonotoneTM.machine G)
  let : Fintype (LocalStack G) := (SATProgramFieldMonotoneTM.machine G).kFin
  have len (k : LocalStack G) : (c.stk k).length ≤ size :=
    (StackRunSize.length_after_run (SATProgramFieldMonotoneTM.machine G) ran k).trans
      (Nat.add_le_add_right (initial_size G raw p n i L fits hi hp hn k) _)
  have cleared := @StackClearTM.run_clear (LocalStack G) (LocalAlphabet G) _ _ (workSlots G) (localSource G) (localSource G)
    (inferInstanceAs (Fintype Bool)) c.stk size len
  have lifted := StackPhaseLink.embed_run (clearPhase G) (clear_injective G) (fun _ => rfl)
    (bank G raw pos neg i (remaining+1)) (StackClearTM.instructions (workSlots G)) (instructions G) (fun _ => rfl) cleared
  let entry := StackPhaseLink.image (clearPhase G) (bank G raw pos neg i (remaining+1))
    (StackClearTM.ready (workSlots G) 0 c.stk)
  have clean := congrArg (fun target => Runs G entry target ((workSlots G).length * (size+1)+1))
    (erasure G raw pos neg i (remaining+1) c)
  exact follow G (clean.mp lifted) (one G (increment G raw pos neg i remaining))

/-- Read the signed row, check all local histories, and clear the local
work tapes before advancing. A bad field halts the outer machine. -/
theorem run_round (G : Generator) {raw : List Bool} {I : ProgramRank.Instance} {header : RankHeaderTM.Header}
    (parsed : ProgramRank.readInstance raw = some I) (headed : RankHeaderTM.readHeader raw = some header)
    (i : Fin I.queries) (positive negative : List Bool)
    (hp : positive.length = I.queries*I.queries) (hn : negative.length = I.queries*I.queries)
    (combine : positive++negative = header.signs) :
    let n := I.queries
    let s := ready G header.circuits (positive.drop (i.val*n)) (negative.drop (i.val*n)) i.val (n-i.val)
    let bound := roundClock G raw.length (selectedClock G raw.length)
    (localRespects G I i → Runs G s
      (ready G header.circuits (positive.drop ((i.val+1)*n)) (negative.drop ((i.val+1)*n)) (i.val+1) (n-(i.val+1))) bound) ∧
    (¬localRespects G I i → ∃ c, Runs G s c bound ∧ c.l = none ∧ readResult c.var = some false) := by
  let n := I.queries
  let L := raw.length
  let F := selectedClock G L
  let pos := List.ofFn (I.signs.positive i)
  let neg := List.ofFn (I.signs.negative i)
  let tailP := positive.drop ((i.val+1)*n)
  let tailN := negative.drop ((i.val+1)*n)
  let r := n-i.val
  let mem := bank G header.circuits tailP tailN i.val r
  obtain ⟨_,signs,arity,fields⟩ := header_info parsed headed
  have decoded := prepare_field G I.signs i header.circuits positive negative L fields hp hn (combine ▸ signs)
  obtain ⟨c,ran,stop,correct⟩ := SATProgramFieldMonotoneTM.run_field_exponential G parsed headed i
  have embedded := StackPhaseLink.embed_run (fieldPhase G) (field_injective G) (fun _ => rfl) mem
    (SATProgramFieldMonotoneTM.instructions G) (instructions G) (fun _ => rfl) ran
  change Runs G _ _ F at embedded
  have ledger := follow G decoded embedded
  have hand := at_verdict G mem c stop
  constructor
  · intro yes
    have test := correct.mpr yes
    simp only [test,ite_true] at hand
    have padding : r = (n-(i.val+1))+1 := by dsimp [r]; have := i.isLt; omega
    have cleaned := clean_and_increment G header.circuits tailP tailN pos neg i.val (n-(i.val+1)) L F fields
      (i.isLt.le.trans arity) List.length_ofFn List.length_ofFn c ran
    rw [← padding] at cleaned
    have advance := follow G (follow G ledger (one G hand)) cleaned
    exact weaken G advance (by change _ ≤ roundClock G L F; unfold roundClock; omega)
  · intro no
    have test : SATProgramFieldMonotoneTM.accepted c = false := Bool.eq_false_iff.mpr fun yes => no (correct.mp yes)
    simp only [test,Bool.false_eq_true,ite_false] at hand
    exact ⟨_,weaken G (follow G ledger (one G hand)) (by change _ ≤ roundClock G L F; unfold roundClock; omega),rfl,rfl⟩

end

end NPOracle.SATProgramAllFieldsTM
