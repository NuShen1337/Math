import Theoretical.Rank.RankProgramLocal

namespace NPOracle.RankTruncation

open BitEmit AdaptiveSATBlocks

namespace Program

variable (D : Program)

def recordBits := D.q + D.q * D.size

def recordVector (e : Transcript D.recordBits) : Transcript D.q :=
  (readPair (m := D.q) (n := D.q * D.size) e).1

/-- The witness table has one row per bit, including unused rows for no answers. -/
def recordAccepts (e : Transcript D.recordBits) : Prop :=
  let y := (readPair (m := D.q) (n := D.q * D.size) e).2
  ∀ i, D.recordVector e i = true →
    D.verify i (history (D.recordVector e) i) (readTable y i) = true

theorem record_iff (v : Transcript D.q) :
    (∃ e, D.recordAccepts e ∧ D.recordVector e = v) ↔ Certified D.system v := by
  constructor
  · rintro ⟨e,ok,rfl⟩ i _ hi
    exact ⟨_,ok i hi⟩
  · intro cert
    have witnesses (i : Fin D.q) :
        ∃ y, v i = true → D.verify i (history v i) y = true := by
      by_cases hi : v i = true
      · obtain ⟨y,hy⟩ := cert i i.isLt hi
        exact ⟨y,fun _ => hy⟩
      · exact ⟨fun _ => false,fun h => (hi h).elim⟩
    choose y ok using witnesses
    let table : Transcript (D.q * D.size) :=
      fun j => y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    have rows : readTable table = y := by
      funext i j
      simp only [readTable,table,Equiv.symm_apply_apply]
    have pair : readPair (m := D.q) (n := D.q * D.size) (Fin.addCases v table) =
        (v,table) := by simp [readPair]
    refine ⟨Fin.addCases v table,?_⟩
    simp only [recordAccepts,recordVector,pair,rows,and_true]
    exact ok

end Program

namespace Uniform

variable {A X : Type} {s : A → List Bool} {D : A → Program} (M : Uniform s D)

include M in
theorem record_length : Counts s (fun a => (D a).recordBits) :=
  M.q.add (M.q.mul M.size)

variable {t : X → List Bool} (u : X → A) (src : Writes t (fun x => s (u x)))
  (e : ∀ x, Transcript (D (u x)).recordBits) (he : Writes t (fun x => List.ofFn (e x)))

include M src he

theorem record_vector : Writes t (fun x => List.ofFn ((D (u x)).recordVector (e x))) :=
  (Writes.blocks (n := fun x => (D (u x)).q * (D (u x)).size)
    (M.q.pull u src) (bits := e) he).1

theorem record_check : Checks t (fun x => (D (u x)).recordAccepts (e x)) := by
  obtain ⟨hv,hy⟩ := Writes.blocks (n := fun x => (D (u x)).q * (D (u x)).size)
    (M.q.pull u src) (bits := e) he
  exact M.certificates u src _ _ hv hy

end Uniform

end NPOracle.RankTruncation
