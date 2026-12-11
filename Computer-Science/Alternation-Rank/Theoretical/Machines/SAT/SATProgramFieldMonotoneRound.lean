import Theoretical.Machines.SAT.SATProgramFieldMonotoneTMModel
import Theoretical.Machines.SAT.SATProgramRankPairTM
import Theoretical.Machines.Core.HistoryPairCounterTM

namespace NPOracle.SATProgramFieldMonotoneTM

open Turing StateTransition SATQueryCertificate

noncomputable section

set_option maxRecDepth 4096

private abbrev step (G : Generator) := TM2.step (instructions G)
abbrev Runs (G : Generator) (a b : Cfg G) (n : Nat) :=
  Nonempty (EvalsToInTime (step G) a (some b) n)

private theorem one (G : Generator) {a b : Cfg G} (h : step G a = some b) : Runs G a b 1 :=
  ⟨⟨⟨1,h⟩,le_rfl⟩⟩

theorem follow (G : Generator) {a b c : Cfg G} {m n : Nat} (h : Runs G a b m) (g : Runs G b c n) : Runs G a c (m+n) := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans (step G) m n a b (some c) h g⟩

theorem widen (G : Generator) {a b : Cfg G} {m n : Nat} (h : Runs G a b m) (le : m ≤ n) : Runs G a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo,h.steps_le_m.trans le⟩⟩

def roundTime (G : Generator) (n : Nat) : Nat := ProgramRank.historyPairTime G n + HistoryPairCounterTM.timeBound n + 2

def asHistory {n : Nat} (p : List Bool) (width : p.length = n) : Transcript n :=
  fun k => p[k.val]'(width ▸ k.isLt)

@[simp] theorem of_asHistory {n : Nat} (p : List Bool) (width : p.length = n) : List.ofFn (asHistory p width) = p := by
  subst n
  exact List.ofFn_getElem

def localVerdict (G : Generator) (I : ProgramRank.Instance) (i : Fin I.queries)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) : Bool :=
  ProgramRank.historyPairBit G I i (asHistory p hp) (asHistory q hq)

private theorem pair_injective (G : Generator) : Function.Injective (pairPhase G).slot := by
  intro x y h
  cases h
  rfl

private theorem counter_injective (G : Generator) : Function.Injective (counterPhase G).slot := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

private theorem pair_banks (G : Generator) {n : Nat} (raw : List Bool) (S : CertificateVerifier.Signs n) (i : Fin n)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) :
    SATProgramHistoryPairTM.tapes G raw i.val (SignedHistoryCompareTM.historyRows S i (asHistory p hp) (asHistory q hq)) =
      pairBank G raw i.val (List.ofFn (S.positive i)) (List.ofFn (S.negative i)) p q := by
  funext k
  cases k with
  | inl t =>
    obtain ⟨b,lane⟩ := t
    cases b <;> cases lane <;>
      simp [SATProgramHistoryPairTM.tapes,SignedHistoryCompareTM.start,SignedHistoryCompareTM.config,
        SignedHistoryCompareTM.plate,SignedHistoryCompareTM.historyRows,pairBank,Function.comp_def,← List.ofFn_eq_map]
  | inr k => rfl

private def outcome (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) (b : Bool) : Cfg G :=
  ⟨some (.inr (.inr false)),.inl (.inr (.inr (some b))),bank G raw i pos neg p q⟩

def stopped (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) (carry : List Unit) (b : Bool) : Cfg G :=
  ⟨none,.inr (some b),bank G raw i pos neg p q carry⟩

private theorem check_pair (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    Runs G (ready G header.circuits i.val pos neg p q)
      (outcome G header.circuits i.val pos neg p q (localVerdict G I i p q hp hq)) (ProgramRank.historyPairTime G raw.length) := by
  let pos := List.ofFn (I.signs.positive i)
  let neg := List.ofFn (I.signs.negative i)
  let rows := SignedHistoryCompareTM.historyRows I.signs i (asHistory p hp) (asHistory q hq)
  obtain ⟨header',h,ran⟩ := ProgramRank.run_rank_history_pair G parsed i (asHistory p hp) (asHistory q hq)
  have eql := Option.some.inj (h.symm.trans headed)
  subst header'
  let s := bank G header.circuits i.val pos neg p q
  let b := localVerdict G I i p q hp hq
  have init := StackPhaseLink.place_agrees (pairPhase G) (pair_injective G) s s
    (SATProgramHistoryPairTM.start G header.circuits i.val rows).stk
    (fun k => (congrFun (pair_banks G header.circuits I.signs i p q hp hq) k).symm) (fun _ _ => rfl)
  have exit : StackPhaseLink.place (pairPhase G) s (SATProgramHistoryPairTM.final G header.circuits i.val rows b).stk = s := init
  have startEq : StackPhaseLink.image (pairPhase G) s (SATProgramHistoryPairTM.start G header.circuits i.val rows) =
      ready G header.circuits i.val pos neg p q := by
    unfold StackPhaseLink.image
    rw [init]
    rfl
  have endEq : StackPhaseLink.image (pairPhase G) s (SATProgramHistoryPairTM.final G header.circuits i.val rows b) =
      outcome G header.circuits i.val pos neg p q b := by
    unfold StackPhaseLink.image
    rw [exit]
    rfl
  have lift := StackPhaseLink.embed_run (pairPhase G) (pair_injective G) (fun _ => rfl) s
    (SATProgramHistoryPairTM.instructions G) (instructions G) (fun _ => rfl) ran
  change Runs G (StackPhaseLink.image (pairPhase G) s (SATProgramHistoryPairTM.start G header.circuits i.val rows))
    (StackPhaseLink.image (pairPhase G) s (SATProgramHistoryPairTM.final G header.circuits i.val rows b)) _ at lift
  rw [startEq,endEq] at lift
  exact lift

private theorem counter_image (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q a b : List Bool)
    (l : Option HistoryPairCounterTM.Label) (r : Option Bool) (carry : List Unit) :
    StackPhaseLink.image (counterPhase G) (bank G raw i pos neg p q) (HistoryPairCounterTM.config l r a b carry) =
      ⟨some (l.elim (.inr (.inr true)) (fun j => .inr (.inl j))),.inr r,bank G raw i pos neg a b carry⟩ := by
  have eq := StackPhaseLink.place_agrees (counterPhase G) (counter_injective G) (bank G raw i pos neg p q)
    (bank G raw i pos neg a b carry) (HistoryPairCounterTM.config l r a b carry).stk (fun k => by cases k <;> rfl)
    (fun k miss => by
      rcases k with ((k|k)|k)
      · obtain ⟨s,lane⟩ := k
        cases s with
        | false =>
          cases lane with
          | left => exact False.elim (miss ⟨.left,rfl⟩)
          | right => exact False.elim (miss ⟨.right,rfl⟩)
          | positive => rfl
          | negative => rfl
        | true => rfl
      · rfl
      · exact False.elim (miss ⟨.carry,by cases k; rfl⟩))
  unfold StackPhaseLink.image
  rw [eq]
  rfl

private theorem enter_counter (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool) :
    step G (outcome G raw i pos neg p q true) = some
      (StackPhaseLink.image (counterPhase G) (bank G raw i pos neg p q) (HistoryPairCounterTM.start p q)) := by
  unfold HistoryPairCounterTM.start
  rw [counter_image]
  rfl

private theorem advance (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool)
    (hp : p.length = i) (hq : q.length = i) :
    Runs G (outcome G raw i pos neg p q true)
      (StackPhaseLink.image (counterPhase G) (bank G raw i pos neg p q) (HistoryPairCounterTM.final p q))
      (1+HistoryPairCounterTM.timeBound p.length) := by
  have counted := StackPhaseLink.embed_run (counterPhase G) (counter_injective G) (fun _ => rfl)
    (bank G raw i pos neg p q) HistoryPairCounterTM.instructions (instructions G) (fun _ => rfl)
    (HistoryPairCounterTM.run_counter p q (hp.trans hq.symm))
  exact follow G (one G (enter_counter G raw i pos neg p q)) counted

private theorem continue_next (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q a b : List Bool)
    (h : HistoryPairCounterTM.next p q = some (a,b)) :
    step G (StackPhaseLink.image (counterPhase G) (bank G raw i pos neg p q) (HistoryPairCounterTM.final p q)) =
      some (ready G raw i pos neg a b) := by
  simp only [HistoryPairCounterTM.final,h,counter_image]
  rfl

private theorem continue_done (G : Generator) (raw : List Bool) (i : Nat) (pos neg p q : List Bool)
    (h : HistoryPairCounterTM.next p q = none) :
    step G (StackPhaseLink.image (counterPhase G) (bank G raw i pos neg p q) (HistoryPairCounterTM.final p q)) =
      some (stopped G raw i pos neg [] (List.replicate q.length false) (List.replicate p.length ()) true) := by
  simp only [HistoryPairCounterTM.final,h,counter_image]
  rfl

private theorem count_budget (G : Generator) {i n : Nat} (h : i ≤ n) :
    ProgramRank.historyPairTime G n+(1+HistoryPairCounterTM.timeBound i)+1 ≤ roundTime G n := by
  unfold roundTime HistoryPairCounterTM.timeBound
  omega

theorem run_round_reject (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) (bad : localVerdict G I i p q hp hq = false) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    Runs G (ready G header.circuits i.val pos neg p q)
      (stopped G header.circuits i.val pos neg p q [] false) (roundTime G raw.length) := by
  have h := check_pair G parsed headed i p q hp hq
  dsimp only at h
  rw [bad] at h
  have done : step G (outcome G header.circuits i.val _ _ p q false) = some (stopped G header.circuits i.val
      (List.ofFn (I.signs.positive i)) (List.ofFn (I.signs.negative i)) p q [] false) := rfl
  exact widen G (follow G h (one G done)) (by unfold roundTime; omega)

theorem run_round_next (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries) (size : i.val ≤ raw.length)
    (p q a b : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) (good : localVerdict G I i p q hp hq = true)
    (next : HistoryPairCounterTM.next p q = some (a,b)) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    Runs G (ready G header.circuits i.val pos neg p q)
      (ready G header.circuits i.val pos neg a b) (roundTime G raw.length) := by
  have h := check_pair G parsed headed i p q hp hq
  dsimp only at h
  rw [good] at h
  have count := advance G header.circuits i.val (List.ofFn (I.signs.positive i)) (List.ofFn (I.signs.negative i)) p q hp hq
  have done := one G (continue_next G header.circuits i.val (List.ofFn (I.signs.positive i))
    (List.ofFn (I.signs.negative i)) p q a b next)
  have joined := follow G (follow G h count) done
  exact widen G joined (hp ▸ count_budget G size)

theorem run_round_done (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) {header : RankHeaderTM.Header}
    (headed : RankHeaderTM.readHeader raw = some header) (i : Fin I.queries) (size : i.val ≤ raw.length)
    (p q : List Bool) (hp : p.length = i.val) (hq : q.length = i.val) (good : localVerdict G I i p q hp hq = true)
    (next : HistoryPairCounterTM.next p q = none) :
    let pos := List.ofFn (I.signs.positive i)
    let neg := List.ofFn (I.signs.negative i)
    Runs G (ready G header.circuits i.val pos neg p q)
      (stopped G header.circuits i.val pos neg [] (List.replicate q.length false) (List.replicate p.length ()) true)
      (roundTime G raw.length) := by
  have h := check_pair G parsed headed i p q hp hq
  dsimp only at h
  rw [good] at h
  have count := advance G header.circuits i.val (List.ofFn (I.signs.positive i)) (List.ofFn (I.signs.negative i)) p q hp hq
  have done := one G (continue_done G header.circuits i.val (List.ofFn (I.signs.positive i))
    (List.ofFn (I.signs.negative i)) p q next)
  have joined := follow G (follow G h count) done
  exact widen G joined (hp ▸ count_budget G size)

end

end NPOracle.SATProgramFieldMonotoneTM
