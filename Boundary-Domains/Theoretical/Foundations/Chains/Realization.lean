import Statement.Foundations.Chains.Systems

/-! # Realizing all pairwise comparisons by monotone local systems -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

variable {ι : Type*} {R : Signs ι} {x y z : Word ι} {j : ι}

theorem history_refl (R : Signs ι) (x : Word ι) (j : ι) : History R x x j :=
  ⟨fun _ _ => le_rfl,fun _ _ => le_rfl⟩

theorem history_trans (h : History R x y j) (k : History R y z j) : History R x z j :=
  ⟨fun i e => (h.1 i e).trans (k.1 i e),fun i e => (k.2 i e).trans (h.2 i e)⟩

theorem realizable_iff (R : Signs ι) (l : List (Word ι)) :
    Realizable R l ↔ l.Pairwise (Compatible R) := by
  rw [List.pairwise_iff_get]
  constructor
  · rintro ⟨f,hf,h⟩ i j hij k hi he
    have hu : f i k (l.get i) = true := ((h i).2 k).trans hi
    have hn := (h i).1 k _ _ he hu
    have ht := hf hij.le k (l.get j)
    rw [hn,(h j).2] at ht
    exact le_antisymm le_top ht
  intro h
  refine ⟨upward R l,?_,fun i => ⟨?_,?_⟩⟩
  · intro i j hij k x
    apply Bool.le_iff_imp.mpr
    intro hx
    obtain ⟨a,ha,hu,he⟩ := of_decide_eq_true hx
    exact decide_eq_true ⟨a,ha.trans hij,hu,he⟩
  · intro j x y hxy hx
    obtain ⟨a,ha,hu,he⟩ := of_decide_eq_true hx
    exact decide_eq_true ⟨a,ha,hu,history_trans he hxy⟩
  · intro j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hx
      obtain ⟨k,hk,hu,he⟩ := of_decide_eq_true hx
      rcases hk.eq_or_lt with rfl|hlt
      · exact hu
      · exact h _ _ hlt j hu he
    · intro hx
      exact decide_eq_true ⟨i,le_rfl,hx,history_refl _ _ _⟩

variable [LinearOrder ι] [Fintype ι]

theorem forward (hr : Acyclic R) (h : Compatible R x y) (hne : x ≠ y) :
    toLex x < toLex y := by
  rcases lt_trichotomy (toLex x) (toLex y) with hs|hs|hs
  · exact hs
  · exact (hne (toLex.injective hs)).elim
  obtain ⟨i,hi,hh⟩ := hs
  obtain ⟨hy,hx⟩ := Bool.lt_iff.mp hh
  have ht : History R x y i :=
    ⟨fun j e => (hi j (hr j i (.inl e))).ge,fun j e => (hi j (hr j i (.inr e))).le⟩
  exact Bool.noConfusion (hy.symm.trans (h i hx ht))

theorem reads_unique (hr : Acyclic R) {f : System ι} (hf : Local R f)
    (hx : Reads f x) (hy : Reads f y) : x = y := by
  have hc {a b : Word ι} (ha : Reads f a) (hb : Reads f b) : Compatible R a b :=
    fun j h he => (hb j).symm.trans (hf _ _ _ he ((ha j).trans h))
  by_contra h
  exact (forward hr (hc hx hy) h).not_gt (forward hr (hc hy hx) (Ne.symm h))

end BoundaryDomains.Flips
