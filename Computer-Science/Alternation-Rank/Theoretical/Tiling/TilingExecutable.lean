import Theoretical.Tiling.TilingExecutableModel
import Theoretical.Tiling.TilingGrid
import Theoretical.Machines.Core.ClockedLayout
import Paper.CompleteNegative
import Theoretical.Tiling.TilingDAG

namespace NPOracle.GridTiling

variable {w d : Nat}

private theorem featureGuardBit_correct (i : Check d) (j : Feature w) :
    featureGuardBit i j = true ↔ featureGuard i j := by
  cases i with
  | inl a => cases j <;> simp [featureGuardBit, featureGuard]
  | inr data =>
    rcases data with ⟨m, a, b⟩
    rcases j with _ | ⟨m', field⟩ <;> simp [featureGuardBit, featureGuard]

private theorem clockGuardBit_correct (i : Check d) (j : Fin (w + w + 1)) :
    clockGuardBit i j = true ↔ clockGuard i j := by
  cases i <;> simp [clockGuardBit, clockGuard]

theorem compileSigns_graph (layout : Layout w d) :
    (compileSigns layout).graph = graphIn layout := by
  unfold CertificateVerifier.Signs.graph graphIn ClockedLayout.graphWithClockGuards
  congr 1 <;> funext i j <;> apply propext <;>
    simp only [compileSigns, ClockedLayout.graph, ClockedLayout.clockGuardEdge, Bool.or_eq_true,
      featureEdges, clockEdges, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, featureGuardBit_correct, clockGuardBit_correct, and_assoc]

private theorem axis_put (v : Bool) (c : Cell w) (j : Fin (2 ^ w)) :
    axisCoordinate v (putAxis v c j) = j.val := by
  cases v <;> rfl

private theorem put_inside (T : Instance w d) (v : Bool) (c : Cell w) (j : Fin (2 ^ w))
    (hc : inside T c) (hj : j.val < T.side) : inside T (putAxis v c j) := by
  cases v
  · exact ⟨hc.1, hj⟩
  · exact ⟨hj, hc.2⟩

private theorem put_successor (v : Bool) (c : Cell w) (j : Fin (2 ^ w))
    (hj : axisCoordinate v c + 1 = j.val) : oriented v c (putAxis v c j) := by
  cases v <;> exact ⟨rfl, hj⟩

private theorem put_predecessor (v : Bool) (c : Cell w) (j : Fin (2 ^ w))
    (hj : j.val + 1 = axisCoordinate v c) : oriented v (putAxis v c j) c := by
  cases v <;> exact ⟨rfl, hj⟩

private theorem oriented_axis_step {v : Bool} {c e : Cell w} (h : oriented v c e) :
    axisCoordinate v c + 1 = axisCoordinate v e := by
  cases v <;> exact h.2

private theorem eq_put_successor {v : Bool} {c e : Cell w} (h : oriented v c e)
    (j : Fin (2 ^ w)) (hj : j.val = axisCoordinate v e) : putAxis v c j = e := by
  cases v
  · exact Prod.ext h.1 (Fin.ext hj)
  · exact Prod.ext (Fin.ext hj) h.1

private theorem eq_put_predecessor {v : Bool} {c e : Cell w} (h : oriented v c e)
    (j : Fin (2 ^ w)) (hj : j.val = axisCoordinate v c) : putAxis v e j = c := by
  cases v
  · exact Prod.ext h.1.symm (Fin.ext hj)
  · exact Prod.ext (Fin.ext hj) h.1.symm

private theorem axis_in_bounds (T : Instance w d) (c : Cell w) (v : Bool) (h : inside T c) :
    axisCoordinate v c < T.side := by
  cases v
  · exact h.2
  · exact h.1

private theorem adjacent_parity (j : Nat) :
    ((j + 1) % 2 == 1) = !(j % 2 == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem incidentAt_at_left (T : Instance w d) (m : Matching)
    (c e : Cell w) (h : matchingEdge T m c e) : incidentAt T m c = some (c, e) := by
  obtain ⟨hc, he, hor, hbit⟩ := h
  have hs := oriented_axis_step hor
  have hbound : axisCoordinate m.1 c + 1 < T.side := hs ▸ axis_in_bounds T e m.1 he
  change c.1.val < T.side ∧ c.2.val < T.side at hc
  unfold incidentAt
  rw [dite_eq_left hc]
  dsimp only
  rw [ite_eq_left hbit, dite_eq_left hbound]
  exact congrArg (fun p : Cell w => some (c, p)) (eq_put_successor hor _ hs)

private theorem incidentAt_at_right (T : Instance w d) (m : Matching)
    (c e : Cell w) (h : matchingEdge T m c e) : incidentAt T m e = some (c, e) := by
  obtain ⟨_, he, hor, hbit⟩ := h
  have hs := oriented_axis_step hor
  have hne : (axisCoordinate m.1 e % 2 == 1) ≠ m.2 := by
    rw [← hs, adjacent_parity, hbit]
    cases m.2 <;> decide
  have hpos : 0 < axisCoordinate m.1 e := by omega
  have hprev : axisCoordinate m.1 e - 1 = axisCoordinate m.1 c := by omega
  change e.1.val < T.side ∧ e.2.val < T.side at he
  unfold incidentAt
  rw [dite_eq_left he]
  dsimp only
  rw [ite_eq_right hne, dite_eq_left hpos]
  exact congrArg (fun p : Cell w => some (p, e)) (eq_put_predecessor hor _ hprev)

private theorem bit_eq_of_not_complement (b c : Bool) (h : (!b) ≠ c) : b = c := by
  cases b <;> cases c <;> simp_all

private theorem incidentAt_sound (T : Instance w d) (m : Matching)
    (c : Cell w) (e : Cell w × Cell w) (h : incidentAt T m c = some e) :
    matchingEdge T m e.1 e.2 ∧ (c = e.1 ∨ c = e.2) := by
  unfold incidentAt at h
  split at h
  · rename_i hc
    dsimp only at h
    split at h
    · rename_i hp
      split at h
      · rename_i hn
        obtain rfl := Option.some.inj h
        exact ⟨⟨hc, put_inside T _ _ _ hc hn, put_successor _ _ _ rfl, hp⟩, Or.inl rfl⟩
      · cases h
    · rename_i hp
      split at h
      · rename_i hn
        obtain rfl := Option.some.inj h
        have hbit : ((axisCoordinate m.1 c - 1) % 2 == 1) = m.2 := by
          have hj : axisCoordinate m.1 c - 1 + 1 = axisCoordinate m.1 c := by omega
          have hh := adjacent_parity (axisCoordinate m.1 c - 1)
          rw [hj] at hh
          rw [hh] at hp
          exact bit_eq_of_not_complement _ _ hp
        have hl := axis_in_bounds T c m.1 hc
        have hbefore : axisCoordinate m.1 c - 1 < T.side := by omega
        have hstep : axisCoordinate m.1 c - 1 + 1 = axisCoordinate m.1 c := by omega
        refine ⟨⟨put_inside T _ _ _ hc hbefore, hc, put_predecessor _ _ _ hstep, ?_⟩,
          Or.inr rfl⟩
        rw [axis_put]
        exact hbit
      · cases h
  · cases h

theorem incidentAt_eq_incident (T : Instance w d) (m : Matching) (c : Cell w) :
    incidentAt T m c = incident T m c := by
  cases h : incident T m c with
  | none =>
    cases hAt : incidentAt T m c with
    | none => rfl
    | some e =>
      rw [(incident_spec T m c e).mpr (incidentAt_sound T m c e hAt)] at h
      cases h
  | some e =>
    obtain ⟨he, hl | hr⟩ := (incident_spec T m c e).mp h
    · rw [hl]
      exact incidentAt_at_left T m e.1 e.2 he
    · rw [hr]
      exact incidentAt_at_right T m e.1 e.2 he

theorem matchingKeyAt_eq_matchingKey (T : Instance w d) (m : Matching) (c : Cell w) :
    matchingKeyAt T m c = matchingKey T m c := by
  simp only [matchingKeyAt, matchingKey, incidentAt_eq_incident]
  cases incident T m c <;> rfl

@[simp] theorem clockCell_clockBits (c : Cell w) (phase : Bool) :
    clockCell (clockBits c phase) = c := by
  calc
    clockCell (clockBits c phase) = finProdFinEquiv.symm (finProdFinEquiv c) := by
      refine congrArg (finProdFinEquiv (m := 2 ^ w) (n := 2 ^ w)).symm (Fin.ext ?_)
      change binaryValue (Fin.init (clockBits c phase)) = c.2.val + 2 ^ w * c.1.val
      rw [clockBits, Fin.init_snoc, addressBits, binaryValue_encode, Nat.mod_eq_of_lt (index_bound c)]
      unfold index
      ac_rfl
    _ = c := Equiv.symm_apply_apply finProdFinEquiv c

theorem realRecordAt_eq (layout : Layout w d) (T : Instance w d) (s : Selection w d) :
    realRecordAt T layout.feature.symm layout.check.symm s = realRecordIn layout T s := by
  unfold realRecordAt realRecordIn
  congr 1
  · funext i
    cases layout.feature.symm i with
    | inl _ => rfl
    | inr data =>
      rcases data with ⟨m, field⟩
      cases field <;> simp only [featureBitsAt, featureBits, matchingKeyAt_eq_matchingKey]
  · funext i
    cases layout.check.symm i with
    | inl _ => rfl
    | inr data =>
      rcases data with ⟨m, a, b⟩
      simp only [checkBitsAt, checkBits, incidentAt_eq_incident]
      cases incident T m s.cell <;> rfl

theorem outputAt_eq_in (layout : Layout w d) (T : Instance w d) (v : RecordBits w d) :
    outputAt T layout.feature.symm layout.check.symm v = outputIn layout T v := by
  apply Bool.eq_iff_iff.mpr
  have h : outputAt T layout.feature.symm layout.check.symm v = true ↔ AcceptingIn layout T v := by
    simp only [outputAt, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      List.all_eq_true, true_implies, beq_iff_eq, realRecordAt_eq, legalAt, decide_eq_true_eq]
    constructor
    · rintro ⟨tile, ⟨hi, hc⟩, hv⟩
      exact ⟨⟨clockCell (ClockedLayout.clock v), tile⟩, ⟨hi, hc⟩, funext hv⟩
    · rintro ⟨s, hs, rfl⟩
      have hc : clockCell (ClockedLayout.clock (realRecordIn layout T s)) = s.cell := by
        simp [realRecordIn]
      exact ⟨s.tile, by simpa only [hc, legal, inside, corner] using hs, by simp [hc]⟩
  exact h.trans (Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))).symm

theorem outputAt_eq (T : Instance w d) (v : RecordBits w d) :
    outputAt T (Fintype.equivFin (Feature w)).symm (Fintype.equivFin (Check d)).symm v =
      output T v :=
  outputAt_eq_in (abstractLayout w d) T v

theorem compiledOutput_eq (T : Instance w d) : compiledOutput T = outputIn (standardLayout w d) T :=
  funext (outputAt_eq_in (standardLayout w d) T)

theorem compiled_thresholds (T : Instance w d) :
    (RankAtLeast (compileSigns (standardLayout w d)).graph (compiledOutput T) (topSystem (queryCount w d))
      (2 * (T.side * T.side)) ↔ FullTiling T) ∧
    (RankAtLeast (FinalOutput.graph (compileSigns (standardLayout w d)).graph) FinalOutput.out
      (FinalOutput.actual (compiledOutput T)) (2 * (T.side * T.side)) ↔ FullTiling T) := by
  rw [compileSigns_graph, compiledOutput_eq]
  exact full_tiling_thresholds_in (standardLayout w d) T

end NPOracle.GridTiling
