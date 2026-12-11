import Theoretical.Hierarchy.Toda.TodaAnswerLanguage
import Theoretical.Hierarchy.Advice.PrefixExtensionPH

namespace NPOracle.PrefixSearch.SecondLevel

open TodaExistential.Timed SATQueryCertificate BitOracleTime BitQuerySubstitution
  RawSATBatch BitEmit Polynomial

variable (K : List Bool → Prop) (p : Polynomial Nat)

noncomputable def task : Task where
  witness := p.comp (X + 1)
  check w c := characteristic K (frame (c.headD false :: w) c.tail)

theorem width (w : List Bool) :
    (task K p).width w = p.eval (w.length + 1) + 1 := by
  simp only [Task.width,task,eval_comp,eval_add,eval_X,eval_one]

private theorem transcript {n : Nat} (s : List Bool) (h : s.length = n) :
    ∃ t : Transcript n, List.ofFn t = s := by
  subst n
  exact ⟨s.get,List.ofFn_get s⟩

theorem defines {L : List Bool → Prop}
    (eq : ∀ w : List Bool, answerLanguage L w ↔
      ∃ t : Transcript (p.eval w.length), K (frame w (List.ofFn t))) :
    (task K p).Defines L := by
  intro w
  constructor
  · let b := characteristic L w
    obtain ⟨t,ht⟩ := (eq (b::w)).mp rfl
    refine ⟨b :: List.ofFn t,?_,?_⟩
    · rw [width,List.length_cons,List.length_ofFn]
      rfl
    · exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr ht
  · rintro (_|⟨b,s⟩) len valid
    · simp [width] at len
    · rw [width,List.length_cons] at len
      obtain ⟨t,ht⟩ := transcript (n := p.eval (b::w).length) s (Nat.succ.inj len)
      have ok : K (frame (b::w) s) :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mp valid
      have he : b = characteristic L w := (eq (b::w)).mpr ⟨t,by rw [ht]; exact ok⟩
      exact congrArg some he

private abbrev Data (p : Polynomial Nat) :=
  {a : List Bool × List Bool // a.2.length = p.eval (a.1.length + 1) + 1}

private def src (a : Data p) := frame (frame a.val.1 a.val.2) []

private def mid (a : Data p) := frame (a.val.2.headD false :: a.val.1) a.val.2.tail

private theorem prepare : Writes (src p) (fun a => a.val.2.headD false :: mid p a) := by
  let q := fun a : Data p => frame a.val.1 a.val.2
  have hq := (read_frame (w := q) (r := fun _ => []) (Writes.input (src p))).1
  obtain ⟨hw,hc⟩ := read_frame (w := fun a : Data p => a.val.1) (r := fun a => a.val.2) hq
  have left := hc.head.append hw
  have right : Writes (src p) (fun a => a.val.2.tail) :=
    (hc.drop (Counts.constant _ 1)).eq fun _ => by simp
  exact hc.head.append ((left.length.unary.append left).append right)

private noncomputable def witnessSize := p.comp (X + 1) + 1
private noncomputable def frameSize := X + 1 + X + witnessSize p
private noncomputable def sourceSize := frameSize p + 1 + frameSize p
private noncomputable def midSize := (X + 1) + 1 + (X + 1) + p.comp (X + 1)

private theorem source_eval (a : Data p) :
    (src p a).length = (sourceSize p).eval a.val.1.length := by
  simp only [src,frame,List.append_nil,List.length_append,ThresholdEncoding.unary_length,a.property,
    sourceSize,frameSize,witnessSize,eval_add,eval_comp,eval_X,eval_one]

private theorem mid_eval (a : Data p) :
    (mid p a).length = (midSize p).eval a.val.1.length := by
  simp only [mid,frame,List.length_append,ThresholdEncoding.unary_length,List.length_cons,
    List.length_tail,a.property,midSize,eval_add,eval_comp,eval_X,eval_one,Nat.add_sub_cancel]

private def report (b ok : Bool) := if ok then some b else none

private theorem result (a : Data p) :
    report (a.val.2.headD false) (characteristic K (mid p a)) =
      verdict (task K p) a.val.1 a.val.2 := by
  obtain ⟨⟨w,_|⟨b,s⟩⟩,h⟩ := a
  · simp at h
  · rfl

theorem verifiable (h : InPNP K) : Verifiable (task K p) := by
  obtain ⟨M,t,run⟩ := pnp_sat h
  let out := fun a : Data p => (verdict (task K p) a.val.1 a.val.2).toList
  have check (a : Data p) : Returns (BitOracleTag.machine M report) answerBit
      (a.val.2.headD false :: mid p a) (out a) ((t.comp (midSize p) + 2).eval a.val.1.length) := by
    have hr := BitOracleTag.run M report (a.val.2.headD false) answerBit (run (mid p a))
    rw [result,mid_eval] at hr
    rw [eval_add,eval_ofNat,eval_comp]
    exact hr
  obtain ⟨A,time,works⟩ := (prepare p).thenOracle (n := fun a => a.val.1.length) (z := out)
    _ _ (source_eval p) check
  refine ⟨A,time,fun w c len => ?_⟩
  rw [width] at len
  exact works ⟨(w,c),len⟩

theorem certificates {L : List Bool → Prop} (h : InSigmaTwo (answerLanguage L)) :
    PrefixSearch.Certified L := by
  obtain ⟨B,hB,q,e⟩ := h
  exact Extension.certified (defines B q e) (verifiable B q hB)

end NPOracle.PrefixSearch.SecondLevel
