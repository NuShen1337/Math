module

public import Paper.CCABatch

@[expose] public section
namespace NuSeal.BatchCCA
variable {T C : Type} {b τ : Nat}
abbrev BaseTab (T : Type) (b τ : Nat) := Word b → Base T b τ
abbrev TagTab (b τ : Nat) := (Word b × Word b) → Word τ
abbrev Test (T : Type) (b τ : Nat) := BaseTab T b τ → TagTab b τ → ℝ

def overlay {K V : Type} [DecidableEq K] (l : List (K × V)) (u : K → V) (s : K) :=
  (lookup s l).getD (u s)

theorem overlay_insert {K V : Type} [DecidableEq K] {s : K} {l : List (K × V)}
    (fresh : lookup s l = none) (v : V) (u : K → V) :
    overlay l (Function.update u s v) = overlay ((s,v)::l) u := by
  funext k; by_cases h : k = s <;> simp_all [overlay,lookup,Function.update]

abbrev Pin (b τ : Nat) := Option ((Word b × Word b) × Word τ)
def pinned (pin : Pin b τ) (f : TagTab b τ) : TagTab b τ :=
  match pin with
  | none => f
  | some (key,v) => Function.update f key v

inductive View (b τ : Nat) : Bool → Type where
  | pre : View b τ false
  | post (msg : Word b) (h : Header b τ) : View b τ true

def View.ban {p} (v : View b τ p) (core : C) : Option (Packet C b τ) :=
  match v with | .pre => none | .post _ h => some (headerPacket core h)

variable [Fintype T]

/-- Average over all completions of the two sparse public tables, with a
designated hidden row and an optional designated challenge tag. -/
noncomputable def world (star : Word b) (special : Base T b τ) (pin : Pin b τ)
    (rows : Rows T b τ) (z : Cells b τ) (f : Test T b τ) :=
  mean fun u : BaseTab T b τ => mean fun t : TagTab b τ =>
    f (Function.update (overlay rows u) star special) (pinned pin (overlay z t))

noncomputable def E {p} (v : View b τ p) (star : Word b) (rt : T)
    (rows : Rows T b τ) (z : Cells b τ) (f : Test T b τ) :=
  match v with
  | .pre => mean fun j => mean fun pad => world star (rt,j,pad) none rows z f
  | .post m h => world star (rt,h.1,m ^^^ h.2.1) (some ((star,h.2.1),h.2.2)) rows z f

theorem E_mono {p} (v : View b τ p) (s : Word b) (rt : T) (r : Rows T b τ) (z : Cells b τ)
    {f g : Test T b τ} (h : ∀ u t, f u t ≤ g u t) : E v s rt r z f ≤ E v s rt r z g := by
  cases v <;> unfold E world <;> repeat' apply mean_mono <;> intros
  all_goals apply h

@[simp] theorem E_const [Nonempty T] {p} (v : View b τ p) (s : Word b) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (x : ℝ) : E v s rt r z (fun _ _ => x) = x := by
  cases v <;> simp [E,world]

theorem E_add {p} (v : View b τ p) (s : Word b) (rt : T) (r : Rows T b τ) (z : Cells b τ)
    (f g : Test T b τ) : E v s rt r z (fun u t => f u t + g u t) =
      E v s rt r z f + E v s rt r z g := by cases v <;> simp [E,world,mean_add]

private theorem world_row [Nonempty T] (s star : Word b) (x : Base T b τ) (pin : Pin b τ)
    (r : Rows T b τ) (z : Cells b τ) (f : Test T b τ) (fresh : lookup s r = none) :
    world star x pin r z f = mean fun v => world star x pin ((s,v)::r) z f := by
  unfold world
  rw [mean_reveal s (fun u => mean fun t => f _ _)]
  simp only [overlay_insert fresh]

theorem E_row [Nonempty T] {p} (v : View b τ p) (star s : Word b) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (f : Test T b τ) (fresh : lookup s r = none) :
    E v star rt r z f = mean fun x => E v star rt ((s,x)::r) z f := by
  cases v with
  | post => exact world_row _ _ _ _ _ _ _ fresh
  | pre =>
    unfold E
    simp_rw [world_row s star _ _ r z f fresh]
    apply Eq.trans (mean_congr (fun _ => mean_comm _))
    apply mean_comm

private theorem world_tag (star : Word b) (x : Base T b τ) (pin : Pin b τ)
    (r : Rows T b τ) (z : Cells b τ) (key : Word b × Word b) (f : Test T b τ)
    (fresh : lookup key z = none) :
    world star x pin r z f = mean fun a => world star x pin r ((key,a)::z) f := by
  unfold world
  conv_lhs => arg 1; ext u; rw [mean_reveal key]
  simp only [overlay_insert fresh]
  apply mean_comm

theorem E_tag {p} (v : View b τ p) (star : Word b) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (key : Word b × Word b) (f : Test T b τ) (fresh : lookup key z = none) :
    E v star rt r z f = mean fun a => E v star rt r ((key,a)::z) f := by
  cases v with
  | post => exact world_tag _ _ _ _ _ _ _ fresh
  | pre =>
    unfold E
    simp_rw [world_tag star _ _ r z key f fresh]
    apply Eq.trans (mean_congr (fun j => mean_comm _))
    apply mean_comm

theorem world_congr (star : Word b) (sp : Base T b τ) (pin : Pin b τ) (r : Rows T b τ)
    (z : Cells b τ) {f g : Test T b τ}
    (h : ∀ u t, let base := Function.update (overlay r u) star sp
                 let tag := pinned pin (overlay z t)
                 f base tag = g base tag) : world star sp pin r z f = world star sp pin r z g :=
  mean_congr (fun u => mean_congr (h u))

theorem E_known_row {p} (v : View b τ p) {star s : Word b} (rt : T) {r : Rows T b τ}
    (z : Cells b τ) {x : Base T b τ} (ne : s ≠ star) (known : lookup s r = some x)
    {f g : Test T b τ} (h : ∀ u t, u s = x → f u t = g u t) :
    E v star rt r z f = E v star rt r z g := by
  have hw (sp : Base T b τ) (pin : Pin b τ) :
      world star sp pin r z f = world star sp pin r z g := by
    apply world_congr; intro u t; apply h; simp [Function.update_of_ne ne,overlay,known]
  cases v <;> simp only [E,hw]

theorem E_known_tag {p} (v : View b τ p) {star : Word b} (rt : T) (r : Rows T b τ)
    {z : Cells b τ} {key : Word b × Word b} {a : Word τ} (ne : key.1 ≠ star)
    (known : lookup key z = some a) {f g : Test T b τ}
    (h : ∀ u t, t key = a → f u t = g u t) :
    E v star rt r z f = E v star rt r z g := by
  cases v with
  | pre =>
    apply mean_congr; intro j; apply mean_congr; intro pad
    apply world_congr; intro u t; apply h; simp [pinned,overlay,known]
  | post msg hdr =>
    apply world_congr; intro u t; apply h
    have hn : key ≠ (star,hdr.2.1) := fun he => ne (congrArg Prod.fst he)
    simp [pinned, Function.update_of_ne hn,overlay,known]

def xorPerm {n : Nat} (m : Word n) : Word n ≃ Word n where
  toFun x := m ^^^ x
  invFun x := m ^^^ x
  left_inv x := by simp [← BitVec.xor_assoc]
  right_inv x := by simp [← BitVec.xor_assoc]

/-- Program the three outer fields when the two adaptive challenge messages are known. -/
theorem program_header (enc : CoreEnc T C b) (star m : Word b) (rt : T) (r : Rows T b τ)
    (z : Cells b τ) (clear : ∀ y, lookup (star,y) z = none) (F : Packet C b τ → Test T b τ) :
    E .pre star rt r z (fun u t => F (honest enc u t star m) u t) =
    mean fun hdr => E (.post m hdr) star rt r z (F (headerPacket (enc star rt) hdr)) := by
  rw [mean_prod]; apply mean_congr; intro j
  rw [mean_prod]
  rw [← mean_equiv (xorPerm m)]
  apply mean_congr; intro y
  unfold E world
  simp only [honest,sealPacket,Function.update_self,pinned,xorPerm,Equiv.coe_fn_mk,
    ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,headerPacket]
  conv_lhs => arg 1; ext u; rw [mean_reveal (star,y)]
  rw [mean_comm]
  apply mean_congr; intro a
  apply mean_congr; intro u
  apply mean_congr; intro raw
  have h : overlay z (Function.update raw (star,y) a) =
      Function.update (overlay z raw) (star,y) a := by
    funext k; by_cases he : k = (star,y) <;> simp_all [overlay,Function.update]
  simp [h]

theorem initial_world [Nonempty T] (star : Word b) (F : Test T b τ) :
    (mean fun u : BaseTab T b τ => mean fun t : TagTab b τ => F u t) =
    mean fun rt : T => E .pre star rt [] [] F := by
  rw [mean_reveal star, mean_prod]
  apply mean_congr; intro rt; rw [mean_prod]; rfl

end NuSeal.BatchCCA
