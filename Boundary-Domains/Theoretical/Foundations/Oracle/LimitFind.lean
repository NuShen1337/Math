import Theoretical.Foundations.Oracle.LimitPair
import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Foundations.Oracle.OracleSearch
import Theoretical.Foundations.Oracle.BoolSearch

/-! # Stabilization through unbounded search -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Computes.minimum {r : A × ℕ → Prop}
    (hr : Computes X r) (h : ∀ a, ∃ n : ℕ, r (a,n)) :
    ∃ w : A → ℕ, Run X w ∧ ∀ a, r (a,w a) ∧ ∀ j, r (a,j) → w a ≤ j := by
  exact ⟨_,hr.first h,fun a => ⟨Nat.find_spec (h a),fun _ => Nat.find_min' (h a)⟩⟩

theorem Stages.find {u : ℕ → Part ℕ} (hu : Stages u) :
    Stages (fun a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> u (Nat.pair a n)) := by
  obtain ⟨f,hf,ef⟩ := hu
  let P (x : ℕ × ℕ) (j : ℕ) := f (Nat.pair x.1 j,x.2) = 0 ∨ x.2 ≤ j
  have hp : Computes Zero (fun z : (ℕ × ℕ) × ℕ => P z.1 z.2) := by
    exact ((hf.comp ((Run.fst.left.npair Run.snd).pair Run.fst.right)).neqNat
      (.const 0)).or (Run.fst.right.nle Run.snd)
  have hex (x : ℕ × ℕ) : ∃ j, P x j := ⟨x.2,Or.inr le_rfl⟩
  obtain ⟨w,hw,ew⟩ := hp.minimum hex
  refine ⟨_, hw,fun i y hy => ?_⟩
  have hy0 := Nat.rfind_spec hy
  have hy' : 0 ∈ u (Nat.pair i y) := by simpa using hy0
  obtain ⟨t,ht⟩ := ef _ _ hy'
  have hl (m : ℕ) (hm : m < y) : ∃ s, ∀ k ≥ s, f (Nat.pair i m,k) ≠ 0 := by
    have hz := Nat.rfind_min hy hm
    obtain ⟨b,hb,e⟩ := (Part.mem_map_iff _).mp hz
    have hne : b ≠ 0 := by simpa [eq_comm] using e
    obtain ⟨s,hs⟩ := ef _ _ hb
    exact ⟨s,fun k hk => (hs k hk).trans_ne hne⟩
  obtain ⟨l,hl'⟩ := bounded_stages hl
  refine ⟨max (max l t) y,fun k hk => ?_⟩
  apply le_antisymm
  · exact (ew (i,k)).2 y (Or.inl (ht k (by omega)))
  · by_contra! he
    obtain ⟨s,hs,h⟩ := hl' _ he
    have hh : P (i,k) (w (i,k)) := (ew _).1
    exact hh.elim (h k (by omega)) (fun h' => by dsimp at h'; omega)

end BoundaryDomains.Effective
