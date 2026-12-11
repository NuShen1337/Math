import Theoretical.Rank.RankClassModel
import Theoretical.Machines.BitOracle.NPProgramBatch
import Theoretical.Hierarchy.Advice.UniformPaddedBatch
import Paper.FlipCount

namespace NPOracle.RankTruncation.OracleMachine

open BitOracleTime RawSATBatch TodaExistential.Timed BitEmit Polynomial PaddedBatch

variable (A : PolynomialSATBatchDecision)

noncomputable def flat : Inputs A.coins.eval := fun w t =>
  { q := slots A w.length
    graph := ⟨fun _ _ => False,fun _ _ => False⟩
    output := (simulator A w.length).output w t
    ask := fun i _ => PaddedBatch.query A w.length w t i }

theorem flat_clock : Clock (flat A) := by
  let s := seed A.coins.eval
  obtain ⟨hw,ht⟩ := read_frame (s := s) (w := Sigma.fst) (r := fun z => List.ofFn z.2)
    (Writes.input s)
  refine ⟨(hw.length.eval A.time).add (Counts.constant s 1),?_,?_,?_⟩
  · intro X t u i j _ _ _
    have no : Checks t (fun _ => False) := (Tests.fixed _ false).check (by simp)
    exact ⟨no,no⟩
  · intro X t u v src hv
    have word := hw.pull u src
    exact simulator_writer A word.length word (fun x => (u x).2) (ht.pull u src) v hv
  · intro X t u i h src hi _
    have word := hw.pull u src
    exact query_writer A word.length word (fun x => (u x).2) (ht.pull u src) i hi

theorem flat_valid (O : List Bool → Prop) : RespectsGraph (flat A) O :=
  fun _ _ _ _ _ _ h => h

theorem flat_answer (O : List Bool → Prop) (w : List Bool) (t : Transcript (A.coins.eval w.length)) :
    (flat A w t).answer O = A.output (characteristic O) w t := by
  have eq : run ((flat A w t).system O) =
      fun i => characteristic O ((simulator A w.length).query w t i) := by
    funext i
    exact Bool.eq_iff_iff.mpr (((run_spec _) i).trans
      (@decide_eq_true_iff _ (Classical.propDecidable _)).symm)
  unfold answer
  rw [eq]
  refine (response A w.length w le_rfl t (characteristic O)).trans ?_
  have same : tape A w.length w t = t := by
    rw [tape,dite_eq_left le_rfl]
    rfl
  rw [same]

theorem flat_bound (w : List Bool) (t : Transcript (A.coins.eval w.length)) :
    let B := flat A w t
    ¬ RankAtLeast B.graph B.output (topSystem B.q) ((A.time+1).eval w.length+1) := by
  intro B h
  have he : WeightEquation B.graph (fun _ => 1) := by
    intro i
    have none (j) : ¬Derived B.graph i j := fun ⟨_,_,falseEdge,_⟩ => falseEdge
    simp only [indicator_false (none _),total_zero,Nat.add_zero]
  have lt := rank_le_score_span he h
  rw [total_const,mul_one,eval_add,eval_one] at lt
  exact Nat.not_succ_le_self _ lt

theorem small_tail (L : List Bool → Prop) : Small L → SmallTail L := by
  rintro ⟨O,np,c,p,M,clock,valid,bound,err⟩
  refine ⟨O,np,c,p,M,clock,valid,fun w => ?_,err⟩
  have eq : (fun t => (M w t).reaches O (p.eval w.length+1)) = (fun _ => False) := by
    funext t
    exact propext (iff_false_intro (fun ht => bound w t (rank_monotone (fun _ _ _ => trivial) ht)))
  rw [eq]
  simp [eventCount]

theorem small_iff (L : List Bool → Prop) : Small L ↔ InBPPNPBatch L := by
  constructor
  · intro h
    obtain ⟨O,np,c,p,M,clock,valid,tail,err⟩ := small_tail L h
    exact tail_batch c p M np clock valid L err tail
  · rintro ⟨O,np,B,err⟩
    exact ⟨O,np,B.coins,B.time+1,flat B,flat_clock B,flat_valid B O,flat_bound B,
      by simpa only [flat_answer] using err⟩

theorem small_tail_iff (L : List Bool → Prop) : SmallTail L ↔ InBPPNPBatch L := by
  constructor
  · rintro ⟨O,np,c,p,M,clock,valid,tail,err⟩
    exact tail_batch c p M np clock valid L err tail
  · exact fun h => small_tail L ((small_iff L).mpr h)

theorem deterministic_iff (L : List Bool → Prop) : SmallDeterministic L ↔ DeterministicBatch L := by
  constructor
  · rintro ⟨O,np,c,p,M,zero,clock,valid,bound,err⟩
    obtain ⟨K,hK,B,coins,spec⟩ := exact_batch c p M np clock valid
      (fun w t h => bound w t (rank_monotone (fun _ _ _ => trivial) h))
    refine ⟨K,hK,B,fun n => (coins n).trans (zero n),fun w t => ?_⟩
    obtain ⟨e,he⟩ := spec w
    exact (he t).2.trans (err w (e t))
  · rintro ⟨O,np,B,zero,err⟩
    exact ⟨O,np,B.coins,B.time+1,flat B,zero,flat_clock B,flat_valid B O,flat_bound B,
      fun w t => (flat_answer B O w t).trans (err w t)⟩

end NPOracle.RankTruncation.OracleMachine
