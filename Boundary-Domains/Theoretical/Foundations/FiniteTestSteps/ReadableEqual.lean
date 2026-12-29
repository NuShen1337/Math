import Theoretical.Foundations.FiniteTestSteps.Accessible

/-! # Extensional equality and reality of varying-order matrices -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {δ : A → ℕ} {M N : ∀ a, IntBlock (δ a)}

theorem over_square {p : ∀ a, Fin (δ a) → Fin (δ a) → Prop} {r : A × ℕ × ℕ → Prop}
    (hd : Run Zero δ) (hr : Computes Zero r) (he : ∀ a i j, p a i j ↔ r (a,i,j)) :
    Computes Zero (fun a => ∀ i j, p a i j) := by
  have hp : Computes Zero (fun u : A × ℕ => ∀ j < δ u.1, r (u.1,u.2,j)) :=
    (hr.comp (Run.fst.left.pair (Run.fst.right.pair Run.snd))).all_lt (hd.comp Run.fst)
  refine (hp.all_lt hd).ext fun a => ?_
  constructor
  · exact fun h i j => (he _ i j).mpr (h i i.isLt j j.isLt)
  · exact fun h i hi j hj => (he _ ⟨i,hi⟩ ⟨j,hj⟩).mp (h _ _)

theorem Readable.equal (hm : Readable M) (hn : Readable N) (hd : Run Zero δ) :
    Computes Zero (fun a => M a = N a) := by
  obtain ⟨f,hf,he⟩ := hm
  obtain ⟨g,hg,hu⟩ := hn
  have hv := over_square (p := fun a i j => M a i j = N a i j) hd (integer_compare hf hg)
    (fun a i j => by rw [he a i j,hu a i j])
  exact hv.ext fun _ => ⟨fun h => Matrix.ext h,fun h => by rw [h];simp⟩

theorem Readable.real (hm : Readable M) (hd : Run Zero δ) :
    Computes Zero (fun a => ∀ i j, (M a i j).im = 0) := by
  obtain ⟨f,hf,he⟩ := hm
  exact over_square hd (integer_real hf) fun a i j => by rw [he a i j]

end BoundaryDomains.FiniteTest
