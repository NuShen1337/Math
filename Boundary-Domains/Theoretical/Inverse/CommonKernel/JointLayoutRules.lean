import Theoretical.Inverse.CommonKernel.FrameRoutes

/-! # Constructing the entire contact layout from a rational list -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

theorem wiring_exists (L : J → Expr V) : Nonempty (Wiring L) := by
  obtain ⟨f,hf,hg⟩ := frame_exists L
  let tree (a : Probe L) : Tree f :=
    { keep := keep a
      base := anchor L
      mem := base_member a
      parent := prev a
      via := through a
      bit := bit a
      height := height a
      prior := fun _ hi he => ⟨(routes a hi he).1,(routes a hi he).2.1⟩
      route := by
        intro i hi he
        have h := (routes a hi he).2.2
        exact Or.inl ⟨(hf _).trans h.1,(hg _).trans h.2.1⟩ }
  let C : Design L :=
    { frame := f
      aux := fun _ => f
      tree := tree
      pin := pin
      uniquePin := unique_pin
      ends := by
        intro a r h
        rw [hf,hg]
        exact covers_pin a r h
      depth := depth
      prior := fun a r h i hi he => (routes a hi he).2.2.2.2 r h }
  exact ⟨⟨C,hf,hg,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem Wiring.pinned [Fintype V] [Fintype J] (S : Wiring L)
    {R : Type} [Ring R] [StarRing R] {F : Location L → R} {M : Wire L → R} :
    S.design.Agreement S.design.levels F M ↔
    ∀ a r, pin a = some r → M r = (S.design.tree a).joinMap F M r := by
  constructor
  · intro h a r hr
    have hn : S.design.depth r < S.design.levels :=
      Nat.lt_succ_of_le (Finset.le_sup (f:=S.design.depth) (Finset.mem_univ r))
    exact h a r ((S.testPin a).trans hr) hn
  · exact fun h a r hr _ => h a r ((S.testPin a).symm.trans hr)

end BoundaryDomains.Common
