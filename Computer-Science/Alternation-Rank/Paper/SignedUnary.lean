import Paper.SignedUnaryModel
import Paper.EmptyRawNP

namespace NPOracle.SignedUnary

open NegativeSharp NegativeRaw BitEmit RankTruncation TodaExistential.Timed
open SATQueryCertificate ThresholdEncoding

theorem frame_iff (w bits : List Bool) (k : Nat) :
    language (frame (frame w bits) (unary k)) ↔
      bits.length = D0.width w * D0.width w + D0.width w * D0.width w ∧
      RankAtLeast (graph (D0.width w) bits) (D0.eval w) (topSystem _) k := by
  have head (a b : List Bool) : instanceWord (frame a b) = a := by
    simp [instanceWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
  have tail (a b : List Bool) : cutWord (frame a b) = b := by
    simp [cutWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
  unfold language WellFormed size circuit edges level
  rw [head,head,tail,tail]
  simp

private def program (u : List Bool) : Program where
  q := size u
  size := 0
  graph := graph (size u) (edges u)
  output := D0.eval (circuit u)
  verify _ _ _ := true

private theorem inputs {X : Type} {s u : X → List Bool} (hu : Writes s u) :
    Writes s (fun x => circuit (u x)) ∧ Writes s (fun x => edges (u x)) ∧
    Counts s (fun x => size (u x)) ∧ Counts s (fun x => level (u x)) := by
  obtain ⟨a,b,_⟩ := fields hu
  obtain ⟨c,d,_⟩ := fields a
  exact ⟨c,d,uniform0.width.pull _ c,b.length.sub (Counts.constant _ 1)⟩

private theorem uniform : RankTruncation.Uniform id program where
  q := (inputs (Writes.input id)).2.2.1
  size := Counts.constant _ 0
  signs := by
    intro X t u i j hu hi hj
    obtain ⟨_,e,n,_⟩ := inputs (u := u) hu
    have idx := hj.add (n.mul hi)
    exact ⟨(e.bit idx).isTrue,((e.drop (n.mul n)).bit idx).isTrue⟩
  output := by
    intro X t u v hu hv
    exact uniform0.eval (fun x => circuit (u x)) v (inputs (u := u) hu).1 hv
  verify := by
    intro X t u i h y _ _ _ _
    exact Tests.fixed _ true

private theorem system (u : List Bool) : (program u).system = topSystem _ := by
  funext i p
  exact propext ⟨fun _ => trivial,fun _ => ⟨fun _ => false,rfl⟩⟩

theorem language_np : InNP language := by
  have valid (u) : (program u).Valid := by
    rw [Program.Valid,system]
    exact fun _ _ _ _ _ => trivial
  have hr : Counts id level := (inputs (Writes.input id)).2.2.2
  have count := uniform.bits id (Writes.input id) hr
  let test := fun u (e : Transcript ((program u).bits (level u))) =>
    WellFormed u ∧ (program u).accepts (level u) e
  have check : ∀ {X : Type} {t : X → List Bool} (u : X → List Bool)
      (e : ∀ x, Transcript ((program (u x)).bits (level (u x)))),
      Writes t u → Writes t (fun x => List.ofFn (e x)) →
      Checks t (fun x => test (u x) (e x)) := by
    intro X t u e hu he
    obtain ⟨c,d,n,k⟩ := inputs hu
    have a := (hu.equalWord ((c.pair d).pair k.unary)).check (fun _ => decide_eq_true_iff)
    have b := (d.length.equal ((n.mul n).add (n.mul n))).check (fun _ => decide_eq_true_iff)
    exact (a.and b).and (uniform.check u hu k e he)
  obtain ⟨O,np,ok⟩ := np_on_inputs count test check
  suffices O = language from this ▸ np
  funext u
  apply propext
  have h := (program u).correct (valid u) (level u)
  rw [Program.reaches,system] at h
  rw [show O u ↔ _ from ok u]
  exact ⟨fun ⟨e,a,b⟩ => ⟨a,h.mp ⟨e,b⟩⟩,fun ⟨a,b⟩ =>
    let ⟨e,c⟩ := h.mpr b
    ⟨e,a,c⟩⟩

end NPOracle.SignedUnary
