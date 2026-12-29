import Theoretical.Inverse.FieldBalance.Subrank

/-! # Orthogonal allocation over the original field -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

theorem allocate_field_ranks (f : I → ℕ) (s : Finset I) {P : Square d}
    (hp : IsProjection P) (hf : Entries F P) (h : ∑ i ∈ s, f i ≤ P.rank) :
    ∃ T : Table I d, Clique T ∧ (∀ i, Entries F (T i)) ∧ (∀ i, P*T i = T i) ∧ ∀ i ∈ s, (T i).rank = f i := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    exact ⟨fun _ => 0,⟨fun _ => projection_zero d,fun _ _ _ => Matrix.zero_mul _⟩,
      fun _ => Entries.zero F,fun _ => Matrix.mul_zero _,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h
    obtain ⟨Q,hq,hpq,hr,hqf⟩ := take_field_rank hp hf ((Nat.le_add_right _ _).trans h)
    have he := remove_rank hp hq hpq
    obtain ⟨U,hu,huf,hpu,hrank⟩ := ih (hp.diff hq hpq) (hf.sub hqf) (by omega)
    have hz (j) : Q * U j = 0 := by
      calc
        _ = Q * ((P-Q) * U j) := by rw [hpu]
        _ = 0 := by rw [← Matrix.mul_assoc,mul_sub,hp.reverse hq hpq,hq.idem,sub_self,zero_mul]
    have hp' (j) : P * U j = U j := by
      have hh := hpu j
      rwa [sub_mul,hz,sub_zero] at hh
    refine ⟨fun j => if j = i then Q else U j,⟨?_,?_⟩,?_,?_,?_⟩
    · intro j
      split
      · exact hq
      · exact hu.proj j
    · intro j k hjk
      split <;> split
      · exact (hjk (by subst j k; rfl)).elim
      · exact hz k
      · exact reverse_zero hq (hu.proj j) (hz j)
      · exact hu.orth _ _ hjk
    · intro j
      dsimp only
      split
      · exact hqf
      · exact huf j
    · intro j
      dsimp only
      split
      · exact hpq
      · exact hp' j
    · intro j hj
      dsimp only
      split
      · subst j
        exact hr
      · rename_i hn
        exact hrank j ((Finset.mem_insert.mp hj).resolve_left hn)

end BoundaryDomains.Compiler
