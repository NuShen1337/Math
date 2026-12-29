import Statement.Foundations.Oracle.JumpData
import Theoretical.Foundations.Oracle.OracleSearch

/-! # A program whose output is the least successful test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Nat.Partrec Denumerable Encodable

theorem search_program {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ c : ℕ, ∀ i y, y ∈ execute (Nat.pair c i) ↔
      r (Nat.pair c i,y) ∧ ∀ j < y, ¬r (Nat.pair c i,j) := by
  have hw : Run Zero (fun n : ℕ => flag r n.unpair) :=
    hr.flag_run.comp Run.id.unpair
  have hp := (Partrec.nat_iff.mp hw.computable).rfind
  obtain ⟨c,hc⟩ := Code.exists_code.mp hp
  refine ⟨encode c,fun i y => ?_⟩
  unfold execute
  rw [Nat.unpair_pair]
  rw [ofNat_encode, hc]
  simp [flag]
  refine Nat.mem_rfind.trans ?_
  simp

theorem search_halt {r : ℕ × ℕ → Prop} (hr : Computes Zero r) :
    ∃ c : ℕ, ∀ i, Halt (Nat.pair c i) ↔ ∃ t, r (Nat.pair c i,t) := by
  obtain ⟨c,hc⟩ := search_program hr
  refine ⟨c,fun i => ?_⟩
  rw [Halt,Part.dom_iff_mem]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,((hc i y).mp hy).1⟩
  · intro h
    exact ⟨Nat.find h,(hc _ _).mpr ⟨Nat.find_spec h,fun j hj => Nat.find_min h hj⟩⟩

theorem list_code {r : ℕ → Prop} (hr : Lists Zero r) :
    ∃ c : ℕ, ∀ i, r i ↔ Halt (Nat.pair c i) := by
  obtain ⟨p,hp,he⟩ := hr
  obtain ⟨c,hc⟩ := search_halt (hp.comp (Run.fst.unpair.right.pair Run.snd))
  exact ⟨c,fun i => by simpa only [Nat.unpair_pair, ← he] using (hc i).symm⟩

end BoundaryDomains.Effective
