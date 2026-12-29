import Statement.Foundations.Busy.StepData
import Theoretical.Foundations.Oracle.Halting
import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Foundations.Oracle.LimitFind

/-! # Time is computable with the halting oracle -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Nat.Partrec Encodable

theorem test_output {i j k : A → ℕ} (hi : Run X i) (hj : Run X j) (hk : Run X k) :
    Computes X (fun a => finiteRun (i a) (j a) = some (k a)) := by
  apply ((simulation hi hj).neqNat hk.succ).ext
  intro a
  exact (encode_injective.eq_iff (a:=finiteRun (i a) (j a)) (b:=some (k a)))

theorem finish_test : Computes Zero (fun p : ℕ × ℕ => Finishes p.1 p.2) := by
  exact ((test_output Run.fst.left Run.snd (Run.fst.right.nsub Run.snd.succ)).and
    ((sees Run.fst.left.left Run.snd).not.all_lt Run.snd)).ex_lt Run.snd

theorem halts_finish {e : ℕ} : Halt e ↔ ∃ t, Finishes e t := by
  constructor
  · intro h
    have hs := halt_seen h
    obtain ⟨y,hy⟩ := seen_iff.mp (Nat.find_spec hs)
    refine ⟨Nat.find hs + 1 + y, Nat.find hs, by omega, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel_left] using hy
    · exact fun _ h' => Nat.find_min hs h'
  · rintro ⟨_,j,_,hj,_⟩
    exact seen_halt (seen_iff.mpr ⟨_,hj⟩)

theorem finish_time {e : ℕ} (he : Halt e) : Finishes e (elapsed e) := by
  exact Nat.sInf_mem (s:={t | Finishes e t}) (halts_finish.mp he)

theorem elapsed_pos {e : ℕ} (he : Halt e) : 0 < elapsed e := by
  obtain ⟨j,h,_,_⟩ := finish_time he
  exact lt_of_le_of_lt (Nat.zero_le _) h

theorem elapsed_none {e : ℕ} (he : ¬Halt e) : elapsed e = 0 := by
  have h : {t | Finishes e t} = ∅ := by
    ext t
    exact iff_of_false (fun h' => he (halts_finish.mpr ⟨t,h'⟩)) id
  rw [elapsed,h,Nat.sInf_empty]

theorem output_lt_elapsed {e y : ℕ} (h : y ∈ execute e) : y < elapsed e := by
  obtain ⟨j,hj,he,_⟩ := finish_time (e:=e) h.fst
  have e' : y = elapsed e - (j+1) := Part.mem_unique h (Code.evaln_sound he)
  omega

theorem elapsed_run : Run jump elapsed := by
  have hh : Computes jump Halt := Run.oracle
  let r (p : ℕ × ℕ) := Finishes p.1 p.2 ∨ (¬Halt p.1 ∧ p.2 = 0)
  have hr : Computes jump r :=
    finish_test.lift.or ((hh.comp Run.fst).not.and (Run.snd.neqNat (.const 0)))
  have he (e : ℕ) : r (e,elapsed e) := by
    by_cases h : Halt e
    · exact Or.inl (finish_time h)
    · exact Or.inr ⟨h,elapsed_none h⟩
  obtain ⟨w,hw,ew⟩ := hr.minimum (fun e => ⟨_,he e⟩)
  refine hw.ext (fun e => le_antisymm ((ew e).2 _ (he e)) ?_)
  rcases (ew e).1 with h|h
  · exact Nat.sInf_le (s:={t | Finishes e t}) h
  · exact (elapsed_none h.1).le.trans (Nat.zero_le _)

end BoundaryDomains.Effective
