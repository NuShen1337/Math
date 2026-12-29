import Theoretical.Foundations.ChainEndpoints.CappedSystems

/-! # A two-question history with two output changes -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

theorem two_questions :
    let R : Signs Bool := ⟨fun _ _ => False,fun i j => i = false ∧ j = true⟩
    let g : System Bool := fun j x => if j then !(x false) else true
    let a : Word Bool := fun _ => false
    let b : Word Bool := fun j => j
    let c : Word Bool := fun j => !j
    let l := [a,b,c]
    let out : Word Bool → Bool := fun x => x true
    Acyclic R ∧ Local R g ∧ Reads g c ∧
    (∃ u : Fin l.length → System Bool, Monotone u ∧
      ∀ i, Local R (u i) ∧ Reads (u i) (l.get i) ∧ u i ≤ g) ∧
    changes out (out a) l = 2 ∧ Legal R out (b,c) := by
  intro R g a b c l out
  have ha : Acyclic R := by
    intro i j h
    rcases h with h|⟨rfl,rfl⟩
    · contradiction
    · decide
  have hg : Local R g := by
    intro j x y hy hx
    cases j
    · rfl
    have h : y false ≤ x false := hy.2 false ⟨rfl,rfl⟩
    change (!x false) = true at hx
    change (!y false) = true
    cases ex : x false
    · rw [ex] at h
      have ey : y false = false := le_antisymm h bot_le
      rw [ey]
      rfl
    rw [ex] at hx
    contradiction
  have hab : Compatible R a b := fun _ he => Bool.noConfusion he
  have hac : Compatible R a c := fun _ he => Bool.noConfusion he
  have hbc : Compatible R b c := by
    intro j hj hh
    have e : j = true := hj
    subst j
    exact absurd (hh.2 false ⟨rfl,rfl⟩ : true ≤ false) (by decide)
  have hp : l.Pairwise (Compatible R) := by simp [l,hab,hac,hbc]
  refine ⟨ha,hg,by intro j; cases j <;> rfl,(bounded_realizable_iff hg l).mpr ⟨hp,?_⟩,
    rfl,forward ha hbc (by intro h; exact Bool.noConfusion (congrFun h false)),hbc,by decide,rfl⟩
  intro i j
  rcases i with ⟨i,hi⟩
  change i < 3 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    cases j <;> intro h <;> first | rfl | exact Bool.noConfusion h

end BoundaryDomains.Flips
