import Paper.EmptyIndependentRawModel
import Paper.EmptyIndependentClock
import Theoretical.Machines.Core.ThresholdEncoding

namespace NPOracle.EmptyIndependent.Raw
open BitEmit TodaExistential.Timed ThresholdEncoding

theorem split_unary (n : Nat) (t : List Bool) : split (unary n ++ t) = (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change split (true :: (unary n ++ t)) = _
    rw [split, ih]

theorem parse_encode (a : Instance) : parse (encode a) = a := by
  cases a with
  | mk n h k =>
    unfold encode parse
    dsimp only
    generalize he : split (unary n ++ (unary k ++ List.ofFn (matrix h))) = p
    have hp := he.symm.trans (split_unary n _)
    subst p
    rw [split_unary, split_unary]
    congr 1
    funext i j
    have lt : (finProdFinEquiv (i,j)).val < (List.ofFn (matrix h)).length := by rw [List.length_ofFn]; exact (finProdFinEquiv (i,j)).isLt
    unfold readMatrix
    rw [List.getElem?_eq_getElem lt,List.getElem_ofFn,Option.getD_some]
    exact congrArg (fun p : Fin n × Fin n => h p.1 p.2) (finProdFinEquiv.symm_apply_apply (i,j))

theorem decode_iff (w : List Bool) (a : Instance) : decode w = some a ↔ encode a = w := by
  constructor
  · unfold decode
    split
    next h => intro e; exact Option.some.inj e ▸ h
    next => simp
  · rintro rfl
    simp [decode,parse_encode]

private theorem padded (w : List Bool) :
    ∃ t, w ++ [false] = unary (split w).1 ++ t := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons b w ih =>
    cases b with
    | false => exact ⟨w ++ [false],rfl⟩
    | true =>
      obtain ⟨t,he⟩ := ih
      exact ⟨t,congrArg (List.cons true) he⟩
variable {A : Type} {s w : A → List Bool}

theorem split_clock (hw : Writes s w) :
    Counts s (fun a => (split (w a)).1) ∧ Writes s (fun a => (split (w a)).2) := by
  choose t ht using fun a => padded (w a)
  have h := (hw.append (Writes.fixed _ [false])).eq ht
  have hn := h.splitUnary.1
  refine ⟨hn,(hw.drop (hn.add (Counts.constant _ 1))).eq fun a => ?_⟩
  generalize w a = l
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> [rfl; exact ih]

theorem parse_clock (hw : Writes s w) :
    Counts s (fun a => (parse (w a)).size) ∧
    Counts s (fun a => (parse (w a)).threshold) ∧
    Writes s (fun a => List.ofFn (matrix (parse (w a)).graph)) := by
  obtain ⟨hn,hr⟩ := split_clock hw
  obtain ⟨hk,hb⟩ := split_clock hr
  refine ⟨hn,hk,Writes.digits (hn.mul hn) (fun a => matrix (parse (w a)).graph) ?_⟩
  let m := fun a => (split (w a)).1 * (split (w a)).1
  refine ((hb.row m).bit (Counts.column _ m)).same fun z => ?_
  simp only [parse,matrix,readMatrix,Prod.mk.eta,Equiv.apply_symm_apply]

theorem valid_test (hw : Writes s w) :
    Tests s (fun a => decide (encode (parse (w a)) = w a)) := by
  obtain ⟨hn,hk,hh⟩ := parse_clock hw
  exact (hn.unary.append (hk.unary.append hh)).equalWord hw

theorem encoding_image_test (hw : Writes s w) :
    Checks s (fun a => ∃ i : Instance, encode i = w a) := by
  apply (valid_test hw).check
  intro a
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩, fun ⟨i,h⟩ => by rw [← h,parse_encode]⟩

theorem reject_invalid {bits : List Bool} (h : decode bits = none) : ¬ language bits := by
  rintro ⟨a,he,_⟩
  rw [(decode_iff bits a).mpr he] at h
  contradiction

theorem language_np : InNP language := by
  have hn := (parse_clock (Writes.input (id : List Bool → List Bool))).1
  let test := fun (w : List Bool) (e : Transcript (parse w).size) =>
    encode (parse w) = w ∧ independent (parse w).graph (support e) = true ∧
      (parse w).threshold ≤ 2 * (support e).card
  have check : ∀ {X : Type} {t : X → List Bool} (u : X → List Bool)
      (e : ∀ x, Transcript (parse (u x)).size), Writes t u →
      Writes t (fun x => List.ofFn (e x)) → Checks t (fun x => test (u x) (e x)) := by
    intro X t u e hu he
    obtain ⟨h,hk,hh⟩ := parse_clock hu
    have valid := independent_test (H := fun i => (parse (u i)).graph) (x := e)
      h h hh he (fun _ => id) (Counts.column _ _)
    have size := support_count (x := e) h he
    exact ((valid_test hu).check (fun _ => decide_eq_true_iff)).and
      (valid.isTrue.and ((hk.le ((Counts.constant _ 2).mul size)).check
      fun _ => decide_eq_true_iff))
  obtain ⟨O,np,ok⟩ := RankTruncation.np_on_inputs hn test check
  suffices O = language from this ▸ np
  funext w
  apply propext
  rw [show O w ↔ _ from ok w]
  constructor
  · rintro ⟨e,he,hs,hk⟩
    exact ⟨parse w,he,(threshold _ _).mpr ⟨support e,hs,hk⟩⟩
  · rintro ⟨a,rfl,h⟩
    obtain ⟨s,hs,hk⟩ := (threshold _ _).mp h
    unfold test
    dsimp only [id]
    rw [parse_encode]
    let e : Transcript a.size := fun i => decide (i ∈ s)
    have he : support e = s := by ext; simp [support,e]
    exact ⟨e,rfl,by rw [he]; exact ⟨hs,hk⟩⟩

end NPOracle.EmptyIndependent.Raw
