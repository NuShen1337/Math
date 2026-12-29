import Theoretical.Inverse.TensorPhases.TensorActs
import Theoretical.Inverse.Phases.PeriodWord

/-! # Two table triples on the tensor product -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {d e : ℕ} {x y : unitary ℂ}

theorem Realizes.tensor (hx : Realizes p d x) (hy : Realizes p e y) :
    Realizes p (d*e) (x*y) := by
  obtain ⟨hd,F,hF,hu,hx⟩ := hx
  obtain ⟨he,G,hG,hv,hy⟩ := hy
  unfold Realizes
  generalize mainWord p = l at hx hy ⊢
  obtain ⟨ρ,hρ,hr⟩ := tensor_rep d e
  let T := fun i => (F i).prod (G i)
  let L := fun i a => T i (left p a)
  let W := readWord L l
  have h₁ : W.1.val = x.val • (1 : Square d) := by
    have h := maps_word (MonoidHom.fst (Square d)ˣ (Square e)ˣ) L l
    exact (congrArg Units.val h.symm).trans hx
  have h₂ : W.2.val = y.val • (1 : Square e) := by
    have h := maps_word (MonoidHom.snd (Square d)ˣ (Square e)ˣ) L l
    exact (congrArg Units.val h.symm).trans hy
  refine ⟨Nat.mul_pos hd he,fun i => ρ.comp (T i),?_,?_,?_⟩
  · exact fun i a => congrArg ρ (Prod.ext (hF i a) (hG i a))
  · exact fun i a => hρ _ _ (hu i a) (hv i a)
  · exact (congrArg Units.val (maps_word ρ L l)).trans (hr _ _ _ _ h₁ h₂)

theorem neutral (p : ℕ) {d : ℕ} (hd : 0 < d) : Realizes p d 1 := by
  let F : Fin 3 → LocalTable p →* (Square d)ˣ := fun _ => 1
  refine ⟨hd,F,fun _ _ => rfl,fun _ _ => one_mem _,?_⟩
  let X : Fin 3 → Root p → (Square d)ˣ := fun _ _ => 1
  have he (a : Symbol p) : evaluate X a = 1 := by
    rcases a with ⟨⟨i,r⟩,b⟩
    cases b <;> simp [evaluate,X]
  change (readWord X _).val = _
  have hr : evaluate X = fun _ => 1 := funext he
  simp [readWord,hr]

theorem Realizes.repeat (hx : Realizes p d x) (he : 0 < e) : Realizes p (d*e) x := by
  simpa using hx.tensor (neutral p he)

end BoundaryDomains.Phase
