import Statement.Foundations.Oracle.JumpData
import Theoretical.Foundations.Oracle.OracleSearch

/-! # Uniform finite simulation and enumeration of halting -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Nat.Partrec Denumerable Encodable

theorem simulation {u v : A → ℕ} (hu : Run X u) (hv : Run X v) :
    Run X (fun a => encode (finiteRun (u a) (v a))) := by
  have he : Primrec₂ (fun i j => encode (finiteRun i j)) :=
    Primrec.encode.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp
        (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))).pair Primrec.fst))
  exact Run.prim he hu hv

theorem sees {u v : A → ℕ} (hu : Run X u) (hv : Run X v) :
    Computes X (fun a => seen (u a) (v a)) := by
  apply ((Run.const 0).nlt (simulation hu hv)).ext
  intro a
  unfold seen
  cases finiteRun (u a) (v a) <;> simp

theorem seen_iff {e t : ℕ} : seen e t ↔ ∃ y, finiteRun e t = some y := by
  exact Option.isSome_iff_exists

theorem seen_mono {e t s : ℕ} (ht : seen e t) (hs : t ≤ s) : seen e s := by
  obtain ⟨y,hy⟩ := seen_iff.mp ht
  exact seen_iff.mpr ⟨y,Code.evaln_mono hs hy⟩

theorem seen_halt {e t : ℕ} (ht : seen e t) : Halt e := by
  obtain ⟨y,hy⟩ := seen_iff.mp ht
  exact (Code.evaln_sound (x:=y) hy).fst

theorem halt_seen {e : ℕ} (he : Halt e) : ∃ t, seen e t := by
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp he
  obtain ⟨t,ht⟩ := Code.evaln_complete.mp hy
  exact ⟨t,seen_iff.mpr ⟨y,ht⟩⟩

theorem halting_list : Lists Zero Halt := by
  exact ⟨_,sees Run.fst Run.snd,fun _ => ⟨halt_seen,fun ⟨_,h⟩ => seen_halt h⟩⟩

end BoundaryDomains.Effective
