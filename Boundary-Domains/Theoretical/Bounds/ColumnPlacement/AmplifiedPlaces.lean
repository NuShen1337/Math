import Theoretical.Bounds.ColumnPlacement.AvailableSize
import Theoretical.Inverse.Forms.GramFrame

/-! # Choosing orthonormal columns in a common physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem amplified_places [Fintype V] {P : Table V d} (hp : Fits F G r P)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) :
    ∃ (s : ℕ) (R : Table V s) (m : V → ℕ) (W : Bases m s) (T : Finset (Fin s)),
      0 < s ∧ d ∣ s ∧ Fits F G r R ∧ (∀ i, Entries F (W i)) ∧
      (∀ i, (W i)ᴴ * W i = 1) ∧ (∀ i, R i * W i = W i) ∧
      (T.card : ℝ)/s = min 1 (score P / ((k : ℝ)/b)) ∧ Nonempty (Allocation k b T m) := by
  let f := Factor.copies F
  have hf : 0 < f := Factor.copies_pos F
  have ha := hp.amplified k
  choose W hw ho he using fun i => Factor.amplified_basis (ha.proj i) (ha.coeff i)
  obtain ⟨T,ht,ht'⟩ := allocate (place_count hp k f) (d*k*f) b
  refine ⟨d*k*f,_,_,W,T,by positivity,dvd_mul_of_dvd_left (dvd_mul_right d k) f,
    ha.amplified f,hw,ho,?_,?_,ht'⟩
  · intro i
    rw [← he i,Matrix.mul_assoc,ho,Matrix.mul_one]
  · rw [ht]
    exact fill_fraction P hd hb hk hf

end BoundaryDomains.Bounds.Capacity
