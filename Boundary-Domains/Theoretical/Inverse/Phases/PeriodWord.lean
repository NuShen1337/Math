import Statement.Inverse.Phases.InducedData
import Theoretical.Inverse.Phases.PeriodClock

/-! # The table word acts by a scalar in a space of dimension six times the period -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable [Fintype K]

theorem central_value (w : Kˣ) :
    (central w).val = repeatedSigns
      (algebraMap K (Blocks w) w.val) (algebraMap K (Blocks w) w.val) := by
  change algebraMap K (SixRows (Blocks w)) w.val = _
  rw [Matrix.algebraMap_eq_diagonal]
  unfold repeatedSigns twoSigns
  congr 1
  funext i
  change algebraMap K (PairBlock (Blocks w)) w.val = _
  rw [Matrix.algebraMap_eq_diagonal]
  simp only [ite_self]
  rfl

theorem central_action (w : Kˣ) (v : Positions w → K) :
    action w (central w) v = w.val • v := by
  let f := (flatten w).trans Matrix.toLinAlgEquiv'
  change (f (algebraMap K (SixRows (Blocks w)) w.val)) v = _
  rw [AlgEquiv.commutes]
  rfl

variable [Algebra (ZMod p) K]

theorem period_word (w : Kˣ) (X : Fin 3 → Root p → (SixRows (Blocks w))ˣ)
    (hx : ∀ a x, (X a x).val = rootValue (letters w) a x) :
    readWord X (mainWord p) = central w := by
  apply Units.ext
  unfold mainWord
  apply read_comm_eq
  rw [image_diagonal (letters w) X hx rfl 1 2 (tone_pair w).1 (tone_pair w).2,
    image_diagonal (letters w) X hx rfl 3 4 (shift_pair (turn w)).1 (shift_pair (turn w)).2,
    signs_product,central_value,signs_product,signs_product]
  change repeatedSigns (tone w * shift (turn w)) (inverseTone w * shift (turn w)⁻¹) = _
  rw [clock_forward,clock_reverse]
  rfl

theorem maps_word {r : ℕ} {G H : Type} [Group G] [Group H]
    (α : G →* H) (X : Fin 3 → Root r → G) (l : List (Symbol r)) :
    readWord (fun i x => α (X i x)) l = α (readWord X l) := by
  unfold readWord
  rw [map_list_prod,List.map_map]
  congr 2
  funext a
  rcases a with ⟨⟨i,x⟩,b⟩
  cases b <;> simp [evaluate]

theorem map_tables {r : ℕ} {G H : Type} [Group G] [Group H]
    (α : G →* H) (F : Fin 3 → LocalTable r →* G)
    (h : ∀ i x, F i (right r x) = F (i+1) (left r x)) (z : G)
    (hz : readWord (fun i x => F i (left r x)) (mainWord r) = z) :
    ∃ T : Fin 3 → LocalTable r →* H, (∀ i x, T i (right r x) = T (i+1) (left r x)) ∧
      readWord (fun i x => T i (left r x)) (mainWord r) = α z := by
  exact ⟨fun i => α.comp (F i),fun i x => congrArg α (h i x),
    (maps_word α _ _).trans (congrArg α hz)⟩

theorem period_tables (w : Kˣ) :
    ∃ F : Fin 3 → LocalTable p →* (SixRows (Blocks w))ˣ,
      (∀ i x, F i (right p x) = F (i+1) (left p x)) ∧
        readWord (fun i x => F i (left p x)) (mainWord p) = central w := by
  obtain ⟨F,hF,hlink⟩ := realize_tables (p:=p) (letters w)
  exact ⟨F,hlink,period_word w (fun i x => F i (left p x)) hF⟩

theorem linear_period (w : Kˣ) :
    ∃ F : Fin 3 → LocalTable p →* ((Positions w → K) ≃ₗ[K] (Positions w → K)),
      (∀ i x, F i (right p x) = F (i+1) (left p x)) ∧
      ∀ v, readWord (fun i x => F i (left p x)) (mainWord p) v = w.val • v := by
  obtain ⟨F,hh,he⟩ := period_tables (p:=p) w
  obtain ⟨T,ht,hs⟩ := map_tables (action w) F hh _ he
  exact ⟨T,ht,fun v => by rw [hs,central_action]⟩

end BoundaryDomains.Phase
