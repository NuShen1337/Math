import Statement.Foundations.RefineClock.InterpreterData
import Theoretical.Foundations.Busy.TimeBound

/-! # Universal simulation and the first positive clock test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Nat.Partrec Denumerable Encodable

variable {M : Interpreter} {A : Type} [Alphabet A]

theorem standard_universal : Universal finiteRun := by
  refine ⟨simulation Run.fst Run.snd,fun c => ?_⟩
  let d := Code.comp c Code.right
  refine ⟨_,(Run.const (encode d)).npair Run.id,fun i y => ?_⟩
  have he : execute (Nat.pair (encode d) i) = c.eval i := by
    unfold execute
    rw [Nat.unpair_pair,ofNat_encode]
    simp [d,Code.eval]
    exact Part.bind_some _ _
  rw [← he]
  exact Code.evaln_complete.symm

theorem Universal.test (h : Universal M) {e j : A → ℕ}
    (he : Run Zero e) (hj : Run Zero j) :
    Computes Zero (fun a => (M (e a) (j a)).isSome = true) := by
  apply ((Run.const 0).nlt (h.1.comp (he.pair hj))).ext
  intro a
  cases M (e a) (j a) <;> simp

theorem Universal.receipt (h : Universal M) {e j y : A → ℕ}
    (he : Run Zero e) (hj : Run Zero j) (hy : Run Zero y) :
    Computes Zero (fun a => M (e a) (j a) = some (y a)) := by
  apply ((h.1.comp (he.pair hj)).neqNat hy.succ).ext
  intro a
  exact (encode_injective.eq_iff (a:=M (e a) (j a)) (b:=some (y a)))

theorem Universal.stop_test (h : Universal M) :
    Computes Zero (fun p : ℕ × ℕ => stopped M p.1 p.2) := by
  exact ((h.receipt Run.fst.left Run.snd (Run.fst.right.nsub Run.snd.succ)).and
    ((h.test Run.fst.left.left Run.snd).not.all_lt Run.snd)).ex_lt Run.snd

theorem stopped_iff {e : ℕ} :
    (∃ t, stopped M e t) ↔ ∃ j y, M e j = some y := by
  constructor
  · rintro ⟨_,j,_,h,_⟩
    exact ⟨j,_,h⟩
  · intro h
    obtain ⟨y,hy⟩ := Nat.find_spec h
    refine ⟨Nat.find h + 1 + y,Nat.find h,by omega,?_,?_⟩
    · simpa only [Nat.add_sub_cancel_left] using hy
    · exact fun _ hi hs => Nat.find_min h hi (Option.isSome_iff_exists.mp hs)

theorem clock_zero {e : ℕ} (h : ¬∃ t, stopped M e t) : clockTime M e = 0 := by
  have he : {t | stopped M e t} = ∅ := by
    ext t
    exact iff_of_false (fun ht => h ⟨t,ht⟩) id
  rw [clockTime,he,Nat.sInf_empty]

end BoundaryDomains.Effective
