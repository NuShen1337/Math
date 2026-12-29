import Theoretical.Inverse.SoftFields.ApproximatingSigns

/-! # One rational orthogonal approximation for an entire real frame -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ}

theorem approximate_frame {U : Square d} (hu : ∀ i j, Coeff.real.admits (U i j))
    (hg : Uᴴ * U = 1) (s : Finset (Fin d)) :
    ∃ W : unitary (Square d), (∀ i j, Coeff.real.admits (W.val i j)) ∧
      (∀ j ∈ s, W.val.col j = U.col j) ∧
      ∃ A : ℕ → Square d, Tendsto A atTop (𝓝 W.val) ∧
        ∀ᶠ n in atTop, A n ∈ unitary (Square d) ∧ ∀ i j, Coeff.rational.admits (A n i j) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,identity_field _,by simp,fun _ => 1,tendsto_const_nhds,
      Eventually.of_forall fun _ => ⟨one_mem _,identity_field _⟩⟩
  | @insert i s _ ih =>
    obtain ⟨W,hw,he,A,ha,hA⟩ := ih
    have hi (j) : star (W.val.col i) ⬝ᵥ W.val.col j = star (U.col i) ⬝ᵥ U.col j := by
      rw [← gram_entry,← gram_entry,hg,← star_eq_conjTranspose,W.property.1]
    obtain ⟨V,hv,hs,hm,hf⟩ := real_step (u:=W.val.col i) (v:=U.col i)
      (fun k => hw k i) (fun k => hu k i) (hi i)
    obtain ⟨B,hb,hB⟩ := rational_symmetry hv hs
    refine ⟨V*W,Coeff.product hv hw,?_,fun n => B n*A n,hb.mul ha,?_⟩
    · intro j hj
      change V.val *ᵥ W.val.col j = U.col j
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hm
      · refine (hf _ ?_).trans (he j hj)
        exact (hi j).trans (by rw [he j hj])
    · filter_upwards [hA,hB] with n h₁ h₂
      exact ⟨mul_mem h₂.1 h₁.1,Coeff.product h₂.2 h₁.2⟩

theorem rational_orthogonal {U : Square d} (hu : ∀ i j, Coeff.real.admits (U i j))
    (hg : Uᴴ * U = 1) :
    ∃ A : ℕ → Square d, Tendsto A atTop (𝓝 U) ∧
      ∀ n, A n ∈ unitary (Square d) ∧ ∀ i j, Coeff.rational.admits (A n i j) := by
  classical
  obtain ⟨W,_,he,A,ha,hA⟩ := approximate_frame hu hg Finset.univ
  have hw : W.val = U := Matrix.ext fun i j => congrFun (he j (Finset.mem_univ _)) i
  rw [hw] at ha
  let good := fun n => A n ∈ unitary (Square d) ∧ ∀ i j, Coeff.rational.admits (A n i j)
  refine ⟨fun n => if good n then A n else 1,ha.congr' ?_,?_⟩
  · filter_upwards [hA] with n hn
    simp only [show good n from hn, ↓reduceIte]
  intro n
  dsimp
  split
  · assumption
  · exact ⟨one_mem _,identity_field _⟩

end BoundaryDomains.Alignment
