import Theoretical.Machines.SAT.SATProgramRawSignsSetup

namespace NPOracle.SATProgramRawSignsTM

open Turing StateTransition SATQueryCertificate

noncomputable section

private theorem terminal (G : Generator) (c : SATProgramAllFieldsTM.Cfg G) (stop : c.l = none) :
    let ok := (SATProgramAllFieldsTM.readResult c.var).getD false
    let t := StackPhaseLink.place (fieldsPhase G) (blank G) c.stk
    let d : Cfg G := ⟨none,.inr (.inr (.inr (some ok))),t⟩
    TM2.step (instructions G) (StackPhaseLink.image (fieldsPhase G) (blank G) c) = some d := by
  dsimp only
  unfold StackPhaseLink.image
  rw [stop]
  change some (TM2.stepAux (instructions G (control G .afterFields)) ((fieldsPhase G).save c.var)
    (StackPhaseLink.place (fieldsPhase G) (blank G) c.stk)) = _
  cases h : (SATProgramAllFieldsTM.readResult c.var).getD false <;>
    simp [TM2.stepAux,fieldsPhase,control,instructions,finish,Sum.elim,h]

private theorem option_ok (b : Option Bool) : b.getD false = true ↔ b = some true := by
  cases b with
  | none => decide
  | some b => cases b <;> decide

/-- For a structurally valid generalized rank input, the same finite TM2
parses the original header, splits the raw sign tables, and verifies signed
monotonicity for every field. A successful run keeps the raw program stream
available for the subsequent witness check. -/
theorem run_raw_signs (G : Generator) {raw : List Bool} {I : ProgramRank.Instance}
    (parsed : ProgramRank.readInstance raw = some I) :
    ∃ header c, RankHeaderTM.readHeader raw = some header ∧ Nonempty (EvalsToInTime (machine G).step
      (initList (machine G) raw) (some c) (timeBound G raw.length (SATProgramAllFieldsTM.selectedClock G raw.length))) ∧
      c.l = none ∧ (verdict c.var = some true ↔ Respects I.signs.graph (ProgramRank.system G I)) ∧
      (verdict c.var = some true → c.stk (input G) = header.circuits) := by
  cases h : RankHeaderTM.readHeader raw with
  | none => simp [ProgramRank.readInstance,h] at parsed
  | some header =>
    obtain ⟨queries,_,_,_⟩ := SATProgramAllFieldsTM.header_info parsed h
    have len := RankHeaderTM.read_header_sign_length h
    let n := I.queries
    let p := header.signs.take (n*n)
    let q := header.signs.drop (n*n)
    have lenP : p.length = n*n := by
      apply List.length_take_of_le
      rw [len,queries]
      dsimp only [n]
      omega
    have lenQ : q.length = n*n := by
      simp only [q,List.length_drop,len,queries,n,Nat.two_mul,Nat.add_sub_cancel_left]
    have joined : p++q = header.signs := List.take_append_drop _ _
    have initialized := run_setup G h p q (by rw [queries]; exact lenP) joined
    rw [queries] at initialized
    obtain ⟨c,ran,stop,correct,saved⟩ := SATProgramAllFieldsTM.run_all_fields G parsed h p q lenP lenQ joined
    have checked := StackPhaseLink.embed_run (fieldsPhase G) (fields_injective G) (fun _ => rfl) (blank G)
      (SATProgramAllFieldsTM.instructions G) (instructions G) (fun _ => rfl) ran
    let bit := (SATProgramAllFieldsTM.readResult c.var).getD false
    let tapes := StackPhaseLink.place (fieldsPhase G) (blank G) c.stk
    let d : Cfg G := ⟨none,.inr (.inr (.inr (some bit))),tapes⟩
    have result : verdict d.var = some true ↔ SATProgramAllFieldsTM.readResult c.var = some true := by
      change some bit = some true ↔ _
      exact (show some bit = some true ↔ bit = true from Option.some_inj).trans (option_ok _)
    have keep : tapes (input G) = c.stk (SATProgramAllFieldsTM.archive G) :=
      StackPhaseLink.place_here (fieldsPhase G) (fields_injective G) _ _ (SATProgramAllFieldsTM.archive G)
    refine ⟨header,d,rfl,follow G (follow G initialized checked) (one G (terminal G c stop)),rfl,result.trans correct,?_⟩
    intro yes
    change tapes (input G) = header.circuits
    rw [keep,saved (result.mp yes)]
    rfl

end

end NPOracle.SATProgramRawSignsTM
