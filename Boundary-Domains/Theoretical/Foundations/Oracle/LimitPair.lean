import Statement.Foundations.Oracle.LimitData
import Theoretical.Foundations.Oracle.AtomLogic

/-! # Stable arrays for pairing and composition -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u v : ℕ → Part ℕ}

theorem Stages.total {w : ℕ → ℕ} (hw : Run Zero w) :
    Stages (fun i => Part.some (w i)) := by
  refine ⟨_,hw.comp Run.fst,fun i y hy => ⟨0, fun _ _ => ?_⟩⟩
  exact (Part.mem_some_iff.mp hy).symm

theorem Stages.pair (hu : Stages u) (hv : Stages v) :
    Stages (fun i => Nat.pair <$> u i <*> v i) := by
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨g,hg,eg⟩ := hv
  refine ⟨_,hf.npair hg,fun i y hy => ?_⟩
  simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff] at hy
  obtain ⟨j,⟨a,ha,rfl⟩,b,hb,rfl⟩ := hy
  obtain ⟨s,hs⟩ := ef i a ha
  obtain ⟨t,ht⟩ := eg i b hb
  exact ⟨max s t,fun k hk => congrArg₂ Nat.pair
    (hs k (le_of_max_le_left hk)) (ht k (le_of_max_le_right hk))⟩

theorem Stages.comp (hu : Stages u) (hv : Stages v) :
    Stages (fun i => v i >>= u) := by
  obtain ⟨f,hf,ef⟩ := hu
  obtain ⟨g,hg,eg⟩ := hv
  refine ⟨_,hf.comp (hg.pair Run.snd),fun i y hy => ?_⟩
  obtain ⟨b,hb,hy⟩ := Part.mem_bind_iff.mp hy
  obtain ⟨s,hs⟩ := eg i b hb
  obtain ⟨t,ht⟩ := ef b y hy
  refine ⟨max s t,fun k hk => ?_⟩
  rw [hs k (le_of_max_le_left hk)]
  exact ht k (le_of_max_le_right hk)

end BoundaryDomains.Effective
