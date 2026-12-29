import Statement.Inverse.Specialize.StaticCommand
import Theoretical.Inverse.PrimitiveCompiler.UnaryBinary

/-! # Loading a parameter and replacing the first register -/

namespace BoundaryDomains.Counter

theorem load_literal (n : ℕ) (s : File) : Does (literal n) s (write s 2 n) := by
  induction n with
  | zero => exact reset s 2
  | succ n ih =>
    have h := up (write s 2 n) 2
    rw [here] at h
    have he : write (write s 2 n) 2 (n+1) = write s 2 (n+1) := by
      funext i
      by_cases hi : i=2 <;> simp [write,hi]
    rw [he] at h
    exact ih.seq h

theorem replace_first {p : Cmd} {s u : File} (hp : Does p s u) (hk : Keeps 3 s u) :
    ∃ t, Does (overwrite p) s t ∧ t 0=u 3 ∧ t 1=s 1 := by
  obtain ⟨t,ht,_,hv,hh⟩ := transfer (write u 0 0) (by decide : 3≠0)
  refine ⟨t,hp.seq ((reset u 0).seq ⟨_,ht⟩),?_,?_⟩
  · simpa [write] using hv
  rw [hh _ (by decide) (by decide),away (by decide : 1≠0),hk 1 (by decide)]

end BoundaryDomains.Counter
