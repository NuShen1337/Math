import Paper.Foundations.Safe.WindowSelection
import Theoretical.Foundations.OracleValues.ReadCuts

/-! # The jump evaluates every fixed-window envelope -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {T : A → Graph} {z : A → ℚ}

theorem measure_envelope (q : Computes Zero query) (hx : Run X jump)
    (ht : Run X T) (hz : Run X z) (hp : ∀ a, 0 ≤ z a) :
    Measures X (fun a => (T a).B (z a)) := by
  have h1 : Run X (fun p : A × ℕ => T p.1) := ht.comp Run.fst
  have h2 : Run X (fun p : A × ℕ => z p.1) := hz.comp Run.fst
  have hr : Run X (fun p : A × ℕ => (1/2:ℚ)^p.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  obtain ⟨D,hD,h⟩ := cap_selection q hx h1 h2 hr (fun _ => hp _) (fun _ => by positivity)
  refine ⟨_,h1.finite_cap hD h2 q,fun a k => ?_⟩
  obtain ⟨hd,he⟩ := h (a,k)
  dsimp only at hd he
  push_cast at he
  rw [cap_eq _ hd (hp _)]
  have hle : capped .complex (T a).G.Adj (D (a,k)) (z a) ≤ (T a).B (z a) :=
    capped_le_envelope _ _ (Rat.cast_nonneg.mpr (hp _)) hd
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 < (1/2:ℝ)^k by positivity]⟩

theorem measure_strict (q : Computes Zero query) (hx : Run X jump) :
    Measures X Graph.A := by
  apply (measure_envelope q hx Run.id (Run.const 0) (fun _ => le_rfl)).ext
  intro a
  rw [Rat.cast_zero]
  rfl

theorem measure_dyadic (q : Computes Zero query) (hx : Run X jump) :
    Measures X (fun p : Graph × ℕ => p.1.B (dyadic p.2)) := by
  have hz : Run X (fun p : Graph × ℕ => (1/2:ℚ)^p.2) :=
    (Run.const (1/2:ℚ)).qpow Run.snd
  exact (measure_envelope q hx Run.fst hz (fun _ => by positivity)).ext
    (fun p => by unfold dyadic; push_cast; rfl)

end BoundaryDomains.Effective
