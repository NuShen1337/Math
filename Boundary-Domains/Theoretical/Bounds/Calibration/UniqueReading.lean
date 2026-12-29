import Theoretical.Bounds.Calibration.CommonOrigin

/-! # Every ordered pair carries the same tuple of letter matrices -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : ProductList L J} {M : Meters (Option J) L s}

theorem same_target (h : obeys (rules S) M)
    (hu : ∀ p, M p S.id = 1) {i j k : Option J}
    (e : i ≠ j) (f : k ≠ j) (a : L) : M (arc e) a = M (arc f) a := by
  by_cases g : k = i
  · subst k;rfl
  · have he := triangle_law h g e f (relation_right S a)
    rwa [hu,mul_one] at he

theorem same_source (h : obeys (rules S) M)
    (hu : ∀ p, M p S.id = 1) {i j k : Option J}
    (e : i ≠ j) (f : i ≠ k) (a : L) : M (arc e) a = M (arc f) a := by
  by_cases g : j = k
  · subst k;rfl
  · have he := triangle_law h e g f (relation_left S a)
    rwa [hu,one_mul] at he

theorem arc_value [Nontrivial J] (h : obeys (rules S) M)
    (hu : ∀ p, M p S.id = 1) (p : Arc (Option J)) (a : L) :
    M p a = M (arc (origin_ne S.pivot)) a := by
  obtain ⟨⟨i,j⟩,e⟩ := p
  cases j with
  | some j =>
    exact (same_target h hu e (origin_ne j) a).trans (same_source h hu _ _ a)
  | none =>
    cases i with
    | none => exact False.elim (e rfl)
    | some i =>
      obtain ⟨j,hn⟩ := exists_ne i
      have hij : some i ≠ some j := fun he => hn (Option.some.inj he.symm)
      exact (same_source h hu e hij a).trans ((same_target h hu hij (origin_ne j) a).trans
        (same_source h hu _ _ a))

theorem one_tuple [Nontrivial J] (h : obeys (rules S) M)
    (hb : ∀ j, M (arc (origin_ne j)) S.id = 1)
    (hf : ∀ p a, Entries F (M p a)) (hm : ∀ p a, M p a ∈ unitary (Square s)) :
    ∃ X, Action F S X ∧ M = uniform (Option J) X := by
  have hu := unit_arcs h hb
  refine ⟨M (arc (origin_ne S.pivot)),⟨hf _,hm _,hu _,?_⟩,
    funext fun p => funext fun a => arc_value h hu p a⟩
  intro a b c he
  obtain ⟨j,hj⟩ := exists_ne S.pivot
  have hd : some S.pivot ≠ some j := fun e => hj (Option.some.inj e.symm)
  have g := triangle_law h (origin_ne _) hd (origin_ne _) (Or.inl he)
  rwa [arc_value h hu (arc hd),arc_value h hu (arc (origin_ne j))] at g

end BoundaryDomains.Bounds.Panels
