import Theoretical.Foundations.GroupTables.UniformLetters
import Theoretical.Foundations.RankObstruction.RankCharge

/-! # Expanding eigenvalue and rank bounds for a word in three overlapping tables -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X : Type} [Group X] {i j : X →* G} {c : X → X →* G}
variable {ρ σ τ : G →* Sq d}

open LocalRepair

variable {T U V : G → (Sq d)ˣ} {ι : Type*}

variable [Fintype G] [Fintype X] [NeZero d]

theorem CentralPair.three_table_word (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    (ht : joinsAt i j T U) (hu : joinsAt i j U V) (hv : joinsAt i j V T)
    {e n : ℕ} (hn' : 0 < n)
    (h : ∀ (R : G → (Sq d)ˣ), R = T ∨ R = U ∨ R = V →
      ∀ φ, ∃ π, repairAt R φ π ((e:ℝ)/n))
    {D : ι → Sq d} (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length) :
    ExpansionBound (w.map D).prod (wordConstant w.length * e / n) := by
  refine word_expansion D w hw hn' ?_
  intro φ η he
  obtain ⟨π₁,h1⟩ := h T (Or.inl rfl) φ
  obtain ⟨π₂,h2⟩ := h U (Or.inr (Or.inl rfl)) φ
  obtain ⟨π₃,h3⟩ := h V (Or.inr (Or.inr rfl)) φ
  have hδ : 0 ≤ (e:ℝ)/n := by positivity
  obtain ⟨A,B,C,ha,hb,hk,hE⟩ := hc.common_forms hp hn hbnd hδ he
    (h1.overlap h2 ht) (h2.overlap h3 hu) (h3.overlap h1 hv)
  have ha' := energy_pos ha.1 hb.1
  have hb' := energy_pos hb.1 hk.1
  have hc' := energy_pos hk.1 ha.1
  refine ⟨A,ha.1,fun t => ?_⟩
  rcases hd t with hT|hU|hV
  · obtain ⟨g,hg⟩ := h1.letter hT
    exact ⟨π₁ g,A,ha.1,ha.2 g,hg,by rw [energy_self]; positivity⟩
  · obtain ⟨g,hg⟩ := h2.letter hU
    exact ⟨π₂ g,B,hb.1,hb.2 g,hg,by linarith⟩
  · obtain ⟨g,hg⟩ := h3.letter hV
    exact ⟨π₃ g,C,hk.1,hk.2 g,hg,by rw [energy_comm]; linarith⟩

theorem CentralPair.direct_expansion (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    (ht : joinsAt i j T U) (hu : joinsAt i j U V) (hv : joinsAt i j V T)
    (hT : T 1 = 1) (hU : U 1 = 1) (hV : V 1 = 1)
    {D : ι → Sq d} (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length) :
    ExpansionBound (w.map D).prod (wordConstant w.length * (mass T+mass U+mass V)) := by
  rw [← Nat.div_one (wordConstant _ * _)]
  refine hc.three_table_word hp hn hbnd ht hu hv Nat.one_pos ?_ hd w hw
  intro R hR φ
  rw [Nat.cast_one]
  apply repairAt.direct
  · rcases hR with rfl|rfl|rfl <;> assumption
  · rcases hR with rfl|rfl|rfl <;> omega

theorem CentralPair.uniform_expansion (hc : CentralPair i j c)
    {p m : ℕ} (hp : Nat.Prime p) (hn : Fintype.card X = p^m) (hbnd : 46080^2 ≤ p)
    (ht : joinsAt i j T U) (hu : joinsAt i j U V) (hv : joinsAt i j V T)
    {S : Type} [Fintype S] (s : S → G) (hs : Generates s)
    (hS : Fintype.card S ≤ 40) (hG : 2 ≤ Fintype.card G)
    {D : ι → Sq d} (hd : Alphabet T U V D) (w : List ι) (hw : 1 ≤ w.length) :
    ExpansionBound (w.map D).prod (242*wordConstant w.length*(mass T+mass U+mass V) /
      Fintype.card G) := by
  rw [mul_comm 242,mul_assoc]
  refine hc.three_table_word hp hn hbnd ht hu hv Fintype.card_pos ?_ hd w hw
  intro R hR φ
  apply repairAt.uniform s hs hS hG R φ
  rcases hR with rfl|rfl|rfl <;> omega

end BoundaryDomains.Forms
