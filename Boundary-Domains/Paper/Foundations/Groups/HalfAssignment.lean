import Theoretical.Foundations.FiniteImages.Rotation
import Paper.Foundations.Groups.VanishingAssignment

/-! # Sharpness of the unweighted rank obstruction over the complex field -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms RankCost LocalRepair

variable {d : ℕ}

theorem halfAction_unitary {X : Sq d} (hx : X ∈ unitary (Sq d)) :
    halfAction d X ∈ unitary (Sq (d+d)) := by
  have hs : star (halfAction d X) = halfAction d (star X) := by
    change star (diagonalPair (X,(1 : Sq d))) = diagonalPair (star X,(1 : Sq d))
    rw [← map_star]
    exact congrArg diagonalPair (Prod.ext rfl (star_one (Sq d)))
  constructor
  · rw [hs,← map_mul,hx.1,map_one]
  · rw [hs,← map_mul,hx.2,map_one]

theorem mass_zero_mul {T : Table d} (h : mass T = 0) (x y : LocalTable Order) :
    T x * T y = T (x*y) := by
  have h₁ : charge T x y = 0 := by
    simp only [mass,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
      Finset.mem_univ,forall_const] at h
    exact h x y
  apply Units.ext
  apply sub_eq_zero.mp
  change Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((T x * T y).val -
    (T (x*y)).val))) = 0 at h₁
  have hn := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h₁)
  exact Matrix.toLin'.injective (hn.trans (map_zero _).symm)

theorem mass_withTrivial {T : Table d} (h : mass T = 0) :
    mass (withTrivial T) = 0 := by
  have he (x y : LocalTable Order) :
      withTrivial T x * withTrivial T y = withTrivial T (x*y) := by
    unfold withTrivial
    rw [← map_mul,mass_zero_mul h]
  simp [mass,charge,he,gap]

theorem phase_withTrivial (T U V : Table d) :
    phase (withTrivial T) (withTrivial U) (withTrivial V) =
      halfAction d (phase T U V) := by
  let f := Units.map (halfAction d)
  have he : readRoots (withTrivial T) (withTrivial U) (withTrivial V) =
      fun i x => f (readRoots T U V i x) := by
    funext i x
    simp only [readRoots,withTrivial,f]
    split_ifs <;> rfl
  unfold phase
  rw [← word_val,← word_val,he,word_of_hom]
  rfl

theorem negative_phase :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table d), Links T U V ∧
      T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq d) ∧ (U g).val ∈ unitary (Sq d) ∧
        (V g).val ∈ unitary (Sq d)) ∧ phase T U V = -1 := by
  let ξ : unitary ℂ := ⟨-1,by constructor <;> simp⟩
  have hp : ξ^(Order^1-1) = 1 := by
    have he : Even (Order^1-1) := ⟨1061683214,by decide⟩
    apply Subtype.ext
    change (-1 : ℂ)^(Order^1-1) = 1
    exact he.neg_one_pow
  obtain ⟨d,hd,T,U,V,hl,hT,hU,hV,hc,hu,hs⟩ := exact_phase 1 (by decide) ξ hp
  refine ⟨d,hd,T,U,V,hl,hT,hU,hV,hc,hu,?_⟩
  simpa [ξ] using hs

theorem half_minimum :
    ∃ (d : ℕ) (_ : NeZero d) (T U V : Table (d+d)) (Z : Sq (d+d)),
      Links T U V ∧ T 1 = 1 ∧ U 1 = 1 ∧ V 1 = 1 ∧ errorSum T U V = 0 ∧
      (∀ g, (T g).val ∈ unitary (Sq (d+d)) ∧ (U g).val ∈ unitary (Sq (d+d)) ∧
        (V g).val ∈ unitary (Sq (d+d))) ∧ Z ∈ unitary (Sq (d+d)) ∧ quartic Z = 0 ∧
      (Z-phase T U V).rank = d ∧ 2 * firstLoss T U V Z = d+d := by
  obtain ⟨d,hd,T,U,V,hl,hT,hU,hV,hc,hu,hs⟩ := negative_phase
  obtain ⟨Z,hZ,hq,hr⟩ := optimal_rotation d
  let f := Units.map (halfAction d)
  have hlinks : Links (withTrivial T) (withTrivial U) (withTrivial V) :=
    ⟨fun x => congrArg f (hl.1 x),fun x => congrArg f (hl.2.1 x),
      fun x => congrArg f (hl.2.2 x)⟩
  have hcost : errorSum (withTrivial T) (withTrivial U) (withTrivial V) = 0 := by
    unfold errorSum at *
    rw [mass_withTrivial (T:=T) (by omega),mass_withTrivial (T:=U) (by omega),
      mass_withTrivial (T:=V) (by omega)]
  refine ⟨d,hd,withTrivial T,withTrivial U,withTrivial V,Z,hlinks,?_,?_,?_,hcost,?_,hZ,hq,?_⟩
  · simp [withTrivial,hT]
  · simp [withTrivial,hU]
  · simp [withTrivial,hV]
  · intro g
    exact ⟨halfAction_unitary (hu g).1, halfAction_unitary (hu g).2.1,
      halfAction_unitary (hu g).2.2⟩
  · have hb := first_loss hlinks hZ
    have he : phase (withTrivial T) (withTrivial U) (withTrivial V) = signPair d := by
      rw [phase_withTrivial,hs]
      rfl
    simp only [firstLoss,hcost,hq,rank_zero,he,zero_add,add_zero] at hb ⊢
    omega

end BoundaryDomains.RootTable
