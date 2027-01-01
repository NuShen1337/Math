import Theoretical.Calibration
import Theoretical.Trajectories

/-! The common tuple and the cost of each individual data constraint. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {X I : Type} {P : I → Formula X} {Y : Assignment P E}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] in
theorem copy_step (L : Frame D E) (U : X → Iso D) (i : I) (k)
    (hk : ((P i).act k).isSome) :
    L.graph (copySite P ⟨i,k,hk⟩) (U (letter P ⟨i,k,hk⟩).1) true =
      L.graph ((P i).path k) ((P i).move U k) true := by
  have hact : (P i).act k = some (letter P ⟨i,k,hk⟩) := (Option.some_get hk).symm
  rw [Formula.move, hact]
  change L.graph (if (letter P ⟨i,k,hk⟩).2 then ((P i).path k).flip else (P i).path k) _ true =
    L.graph _ (direction U (letter P ⟨i,k,hk⟩)) true
  unfold direction
  split
  · exact L.reverse ((P i).path k) (U (letter P ⟨i,k,hk⟩).1).symm true
  · rfl

omit [FiniteDimensional ℂ D] in
theorem empty_step (U : X → Iso D) (i : I) (k) (hk : ¬ ((P i).act k).isSome) :
    (P i).move U k = ident D := by
  have ht : (P i).act k = none := Option.not_isSome_iff_eq_none.mp hk
  rw [Formula.move,ht]

variable [Fintype I] [Fintype X]

namespace Readings
variable (R : Readings Y D)

theorem step (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (i) (k) :
    Loss (R.L.graph ((P i).path k) ((P i).move R.vars k) true)
      (Y.main (stepOut P i k)) (7049*Y.gap) := by
  unfold stepOut
  split
  · next hk =>
    rw [← copy_step R.L R.vars i k hk]
    exact R.replica h he _
  · next hk =>
    rw [empty_step R.vars i k hk]
    exact (R.reference h he _ _).weaken (by omega)

theorem sign (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (i : I) :
    Loss ((P i).signs R.L) (Y.test (.inr (.inr i))) (28196*Y.gap) := by
  obtain ⟨Z,hz,ho,dz⟩ := R.start h he (.inr (.inr i))
  let F := (P i).terms.erase (P i).first
  let W (k) := if hk : k ∈ F then
    (R.L.graph ((P i).signPair k hk) (ident D) ((P i).signBit k))ᗮ else ⊤
  have hw : ∀ k ∈ F, Loss Z (W k) (2428*Y.gap) := by
    intro k hk
    rw [show W k = _ from dite_eq_left hk]
    exact ((R.reference h he _ _).trim (h.link (.sign i k hk))).restrict hz
  obtain ⟨T,ht,htw,dt⟩ := trim_family F W hw
  have hi : T ≤ (P i).signs R.L := by
    intro z hv
    apply (P i).signs_of R.L (ho z (ht hv))
    intro k hk
    have hy := htw k hk hv
    have hmem : k ∈ F := hk
    unfold W at hy
    rw [dite_eq_left hmem,R.L.graph_iff] at hy
    exact hy
  have nf : F.card ≤ 11 := by
    have hm : (P i).terms.card ≤ (P i).n := by simpa using Finset.card_le_univ (P i).terms
    unfold F
    rw [Finset.card_erase_of_mem (P i).mem]
    have := (P i).cap
    omega
  have dd := Nat.mul_le_mul_right (2428*Y.gap) nf
  apply loss_of_common hi (ht.trans hz)
  rw [Formula.signs_dim]
  omega

theorem data (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) (i : I) :
    finrank ℂ (Y.data i) + rk ((P i).residual R.vars) ≤ finrank ℂ D + 114179*Y.gap := by
  obtain ⟨Z,hz,ho,dz⟩ := R.L.support_cut (P i).recordSupport R.axis (h.off i)
  let W (k) := (R.L.graph ((P i).path k) ((P i).move R.vars k) true)ᗮ
  have hw (k) : Loss Z (W k) (7049*Y.gap) :=
    ((R.step h he i k).trim (h.step i k)).restrict hz
  obtain ⟨T,ht,htw,dt⟩ := trim_family Finset.univ W (fun k _ => hw k)
  obtain ⟨S,hs,hsign,ds⟩ := (((R.sign h he i).trim (h.sign i)).restrict (ht.trans hz)).witness
  have hi : S ≤ (P i).records R.vars R.L := by
    intro z hv
    apply (P i).into_records R.vars R.L (ho z (ht (hs hv))) _ (hsign hv)
    intro k
    exact (R.L.negative ((P i).path k) _ _).mp (htw k (Finset.mem_univ k) (hs hv))
  rw [Finset.card_univ,Fintype.card_fin] at dt
  have := Nat.mul_le_mul_right (7049*Y.gap) (P i).cap
  have := (P i).records_dim R.vars R.L
  have := finrank_mono hi
  omega

end Readings

/-- All constraints use the same original variables. There is no
minimization inside the universal quantifier over data vertices. -/
theorem common_tuple (h : Y.Valid) (he : finrank ℂ E = 15*finrank ℂ D) :
    ∃ U : X → Iso D, ∀ i, finrank ℂ (Y.data i) + rk ((P i).residual U) ≤
      finrank ℂ D + 114179*Y.gap := by
  obtain ⟨R⟩ := h.readings he
  exact ⟨R.vars,R.data h he⟩

end Fifteen
end
