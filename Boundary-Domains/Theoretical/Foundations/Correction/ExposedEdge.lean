import Statement.Foundations.Correction.CorrectionData
import Theoretical.Inverse.GraphScore.SimpleReader
import Theoretical.Foundations.Tables.Optimality

/-! # Two selected answers coincide with the corresponding frame vertices -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem selected_ne : selected false ≠ selected true := by
  simp [selected,block]

theorem first (j : Fin k) : atPair j (selected false) = .inl 0 := by
  simp [atPair]

theorem second (j : Fin k) : atPair j (selected true) = .inl j.succ := by
  simp [atPair,selected_ne.symm]

theorem inject_pair (j : Fin k) : Function.Injective (atPair j) := by
  intro a b
  unfold atPair
  split_ifs <;> simp_all [Ne.symm (Fin.succ_ne_zero j)]

theorem irreflexive (u : Site k) : ¬tests u u := by
  rintro (⟨i,j,h,rfl,he⟩|⟨j,a,b,h,rfl,he⟩)
  · exact h (Sum.inl.inj he)
  · exact Compiler.reader_no_loop a (by rwa [← inject_pair j he] at h)

theorem graph_iff (u v : Occ k n) :
    (graph k n).Adj u v ↔ tests (label u) (label v) ∨ tests (label v) (label u) := by
  change (_ ≠ _ ∧ _) ↔ _
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  exact irreflexive _ (h.elim id id)

theorem pullback {P : Table (Site k) d} (hp : Fits F tests z P) (n : ℕ) :
    Fits F (graph k n).Adj z (P ∘ label) := by
  refine ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun u v h => ?_⟩
  rcases (graph_iff u v).mp h with he|he
  · exact hp.edge _ _ he
  · change ‖P (label u) * P (label v)‖ ≤ z
    rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,(hp.proj _).hermitian,
      (hp.proj _).hermitian]
    exact hp.edge _ _ he

theorem main_fits {P : Table (Site k) d} (hp : Fits F tests z P) :
    Fits F (fun i j => i ≠ j) z (P ∘ Sum.inl) :=
  ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun i j hn => hp.edge _ _ (.inl ⟨i,j,hn,rfl,rfl⟩)⟩

theorem arm_fits {P : Table (Site k) d} (hp : Fits F tests z P) (j : Fin k) :
    Fits F edge z (P ∘ atPair j) :=
  ⟨fun _ => hp.proj _,fun _ => hp.coeff _,fun a b h => hp.edge _ _ (.inr ⟨j,a,b,h,rfl,rfl⟩)⟩

end BoundaryDomains.Correction
