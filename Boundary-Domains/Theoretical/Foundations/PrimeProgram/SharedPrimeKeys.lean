import Statement.Foundations.PrimeProgram.PrimeTests

/-! # Canonical labels for all three multiplications -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p d : ℕ}

variable {X : BoundaryDomains.Table (PrimeKey p) d}

theorem primary_key (i : Fin 3) (x : Root p) (hx : x ≠ 1) :
    sharedKey i (left p x) = (i,left p x) := by
  have h : left p x ≠ right p (Multiplicative.ofAdd (left p x).y) :=
    fun he => hx (congrArg LocalTable.x he)
  simp only [sharedKey,ite_eq_right h]

theorem prime_read_one (h : Feasible .complex X) (i : Fin 3) :
    primeRead h i 1 = 1 := by
  simp [primeRead]

theorem prime_read_link (h : Feasible .complex X) (i : Fin 3) (x : Root p) :
    primeRead h i (right p x) = primeRead h (i+1) (left p x) := by
  by_cases hx : x = 1
  · rw [hx,map_one,map_one,prime_read_one,prime_read_one]
  have hl : left p x ≠ 1 := fun he => hx (congrArg LocalTable.x he)
  have hr : right p x ≠ 1 := fun he => hx (congrArg LocalTable.y he)
  have he : sharedKey i (right p x) = (i+1,left p x) := by
    change (if right p x = right p x then _ else _) = _
    rw [ite_eq_left rfl]
    rfl
  apply Units.ext
  rw [primeRead,primeRead,ite_eq_right hr,ite_eq_right hl]
  change X (some (sharedKey i (right p x))) = X (some (sharedKey (i+1) (left p x)))
  rw [primary_key _ _ hx,he]

theorem prime_write_feasible {T : PrimeEntry p d} {Z : Sq d}
    (hu : ∀ i g, (T i g).val ∈ unitary (Sq d)) (hz : Z ∈ unitary (Sq d)) :
    Feasible .complex (primeWrite T Z) := by
  rintro (_|⟨i,g⟩)
  · exact ⟨hz,fun _ _ => trivial⟩
  exact ⟨hu i g,fun _ _ => trivial⟩

theorem prime_read_write {T : PrimeEntry p d} {Z : Sq d}
    (ho : ∀ i, T i 1 = 1)
    (hl : ∀ i x, T i (right p x) = T (i+1) (left p x))
    (hw : Feasible .complex (primeWrite T Z)) : primeRead hw = T := by
  funext i g
  by_cases he : g = 1
  · rw [he,prime_read_one,ho]
  apply Units.ext
  rw [primeRead,ite_eq_right he]
  dsimp only [sharedKey]
  split
  · rename_i h
    exact congrArg Units.val ((hl i _).symm.trans (congrArg (T i) h.symm))
  rfl

end BoundaryDomains.RootTable
