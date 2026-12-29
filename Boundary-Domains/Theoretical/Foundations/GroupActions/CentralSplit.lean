import Theoretical.Foundations.GroupActions.CharacterBound

/-! # Decomposition by central averages without choosing characters -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

variable {ρ : G →* Sq d} {i : X →* G} {j : Y →* G} {c : Y → X →* G}

variable [Fintype X]

theorem average_zero [Fintype G] (ρ : G →* Sq d) : average ρ 0 = 0 := by
  simp [average,pull]

theorem split_projection {T : Type} (ρ : G →* Sq d) (c : T → X →* G) (A : Sq d) (y : T) :
    SplitAt ρ c (average (ρ.comp (c y)) A) y ∧
    SplitAt ρ c (A-average (ρ.comp (c y)) A) y := by
  have he := average_fixed (average_invariant (ρ.comp (c y)) A)
  exact ⟨Or.inl he,Or.inr (by rw [average_sub,he,sub_self])⟩

theorem CentralPair.split_preserves (hc : CentralPair i j c) {A : Sq d} {y : Y}
    (hs : SplitAt ρ c A y) (z : Y) :
    SplitAt ρ c (average (ρ.comp (c z)) A) y ∧
    SplitAt ρ c (A-average (ρ.comp (c z)) A) y := by
  have he := commute_average ρ (i := c y) (j := c z)
    (fun x u => hc.central y x (c z u)) A
  rcases hs with ha|ha
  · exact ⟨Or.inl (he.trans (by rw [ha])),Or.inl (by rw [average_sub,he,ha])⟩
  · exact ⟨Or.inr (he.trans (by rw [ha,average_zero])),
      Or.inr (by rw [average_sub,he,ha,average_zero,sub_zero])⟩

theorem CentralPair.split_energy [Fintype Y] (hc : CentralPair i j c) (h : Isometric ρ)
    (A : Sq d) (z : Y) :
    trSquare (average (ρ.comp j) A) =
      trSquare (average (ρ.comp j) (average (ρ.comp (c z)) A)) +
      trSquare (average (ρ.comp j) (A-average (ρ.comp (c z)) A)) := by
  have he := commute_average ρ (i := c z) (j := j)
    (fun x y => hc.central z x (j y)) A
  rw [average_sub,← he,average_deficit (h.comp (c z))]
  ring

theorem CentralPair.projection_bound [Fintype Y] (hc : CentralPair i j c)
    (h : Isometric ρ) {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m)
    {A : Sq d} (ha : A.IsHermitian) (hi : Invariant (ρ.comp i) A) (ho : PerpFixed ρ A) :
    p * trSquare (average (ρ.comp j) A) ≤ trSquare A := by
  classical
  suffices aux : ∀ s : Finset Y, ∀ A : Sq d, A.IsHermitian → Invariant (ρ.comp i) A →
      PerpFixed ρ A → (∀ y, y ∉ s → SplitAt ρ c A y) →
        p * trSquare (average (ρ.comp j) A) ≤ trSquare A from
    aux univ A ha hi ho (fun y hy => False.elim (hy (mem_univ y)))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro T ht hu hv hw
    exact hc.split_bound h hp hn ht hu hv (fun y => hw y (notMem_empty _))
  | @insert z s _ ih =>
    intro T ht hu hv hw
    let Z := average (ρ.comp (c z)) T
    have hZ : Z.IsHermitian := average_hermitian _ ht
    have hI : Invariant (ρ.comp i) Z := central_preserves
      (fun x u => hc.central z x (i u)) hu
    have hP : PerpFixed ρ Z := hv.average h (c z)
    have hs (y : Y) (hy : y ∉ s) : SplitAt ρ c Z y ∧ SplitAt ρ c (T-Z) y := by
      by_cases he : y=z
      · subst y
        exact split_projection _ _ _ _
      · exact hc.split_preserves (hw y (by simp [he,hy])) z
    have h1 := ih Z hZ hI hP (fun y hy => (hs y hy).1)
    have h2 := ih (T-Z) (ht.sub hZ) (hu.sub hI) (hv.sub hP) (fun y hy => (hs y hy).2)
    have he : trSquare (T-Z) = trSquare T - trSquare Z := average_deficit (h.comp (c z)) T
    rw [hc.split_energy h T z,mul_add]
    exact (add_le_add h1 h2).trans (by rw [he]; linarith)

theorem CentralPair.angle [Fintype Y] (hc : CentralPair i j c)
    (h : Isometric ρ) {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card Y = p^m)
    {A B : Sq d} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hi : Invariant (ρ.comp i) A) (hj : Invariant (ρ.comp j) B) (ho : PerpFixed ρ A) :
    (p:ℝ)*tprod A B ^2 ≤ trSquare A * trSquare B := by
  rw [tprod_comm,← tprod_average (h.comp j) hj,tprod_comm]
  apply (mul_le_mul_of_nonneg_left
    (trace_cauchy (average_hermitian _ ha) hb) (Nat.cast_nonneg p : (0:ℝ) ≤ p)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc.projection_bound h hp hn ha hi ho) (trSquare_nonneg hb)

end BoundaryDomains.Forms
