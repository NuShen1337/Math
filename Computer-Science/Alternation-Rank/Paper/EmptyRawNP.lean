import Paper.EmptyRawModel
import Paper.NegativeRawDirect
import Paper.NegativePP
import Theoretical.Rank.RankProgramNP

namespace NPOracle.EmptyRaw

open BitEmit NegativeSharp NegativeRaw TodaExistential.Timed RankTruncation
open SATQueryCertificate ThresholdEncoding

private def program (w : List Bool) : Program where
  q := D0.width w
  size := 0
  graph := EmptyIndependent.empty _
  output := D0.eval w
  verify _ _ _ := true

private theorem uniform : RankTruncation.Uniform id program where
  q := uniform0.width
  size := Counts.constant _ 0
  signs := by
    intro X t u i j _ _ _
    have h : Checks t (fun _ => False) := (Tests.fixed t false).check fun _ => by simp
    exact ⟨h,h⟩
  output := by
    intro X t u v hu hv
    exact uniform0.eval u v hu hv
  verify := by
    intro X t u i h y _ _ _ _
    exact Tests.fixed _ true

private theorem system (w : List Bool) : (program w).system = topSystem _ := by
  funext i p
  exact propext ⟨fun _ => trivial,fun _ => ⟨fun _ => false,rfl⟩⟩

private theorem valid (w : List Bool) : (program w).Valid := by
  unfold Program.Valid
  rw [system]
  exact fun _ _ _ _ _ => trivial

theorem language_iff (u : List Bool) : language u ↔
    u = frame (instanceWord u) (unary (level u)) ∧
    (program (instanceWord u)).reaches (level u) := by
  rw [Program.reaches,system]
  constructor
  · rintro ⟨w,k,rfl,h⟩
    have hw : instanceWord (frame w (unary k)) = w := by
      simp [instanceWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
    have hk : level (frame w (unary k)) = k := by
      simp [level,cutWord,frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
    rw [hw,hk]
    exact ⟨rfl,h⟩
  · exact fun h => ⟨_,_,h⟩

theorem language_np : InNP language := by
  obtain ⟨hw,hk,_⟩ := fields (Writes.input (id : List Bool → List Bool))
  have hr : Counts id level := hk.length.sub (Counts.constant _ 1)
  have count := uniform.bits instanceWord hw hr
  let test := fun u (e : Transcript ((program (instanceWord u)).bits (level u))) =>
    u = frame (instanceWord u) (unary (level u)) ∧
      (program (instanceWord u)).accepts (level u) e
  have check : ∀ {X : Type} {t : X → List Bool} (u : X → List Bool)
      (e : ∀ x, Transcript ((program (instanceWord (u x))).bits (level (u x)))),
      Writes t u → Writes t (fun x => List.ofFn (e x)) →
      Checks t (fun x => test (u x) (e x)) := by
    intro X t u e hu he
    have a := hw.pull u hu
    have b := hr.pull u hu
    exact ((hu.equalWord (a.pair b.unary)).check (fun _ => decide_eq_true_iff)).and
      (uniform.check (fun x => instanceWord (u x)) a b e he)
  obtain ⟨O,np,ok⟩ := np_on_inputs count test check
  suffices O = language from this ▸ np
  funext u
  apply propext
  rw [language_iff,← Program.correct _ (valid _),show O u ↔ _ from ok u]
  exact ⟨fun ⟨e,h,g⟩ => ⟨h,e,g⟩,fun ⟨h,e,g⟩ => ⟨e,h,g⟩⟩

end NPOracle.EmptyRaw
