import Binary1639
import Names1639

/-! Boolean-valued equality on sections of a group. The labelled sections
of a host need only cover its elements locally, so the index of an element
can be a new name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped commutatorElement
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ : Cardinal.{u}} {B G H : Type u} [CompleteBooleanAlgebra B] [Group G] [Group H]

structure EqValue (B G : Type u) [CompleteBooleanAlgebra B] [Group G] where
  eq : G → G → B
  refl : ∀ a, eq a a = ⊤
  symm : ∀ a b, eq a b = eq b a
  trans : ∀ a b c, eq a b ⊓ eq b c ≤ eq a c
  mul : ∀ a b c d, eq a b ⊓ eq c d ≤ eq (a*c) (b*d)
  inv : ∀ a b, eq a b ≤ eq a⁻¹ b⁻¹

def SectionModels (p : B) (V : ℕ → B) (D : EqValue B G) : Prop :=
  ∀ (e : GroupWord × GroupWord) (v : ℕ → G),
    p ⊓ V (equationCode e) ≤ D.eq (e.1.eval v) (e.2.eval v)

def SectionEmbed (p : B) (D : EqValue B G) (T : EqValue B H) (f : G → H) : Prop :=
  (∀ a b, p ⊓ D.eq a b = p ⊓ T.eq (f a) (f b)) ∧
  (∀ a b, p ≤ T.eq (f (a*b)) (f a * f b))

def SectionCover (p : B) (κ : Cardinal.{u}) (V : ℕ → B) {J : Type u}
    (Y : J → Type u) [∀ j, Group (Y j)] (T : ∀ j, EqValue B (Y j)) : Prop :=
  ∀ (S : Type u) [Group S], #S ≤ κ → ∀ (D : EqValue B S), SectionModels p V D →
    ∀ q : B, ⊥ < q → q ≤ p → ∃ j, ∃ s : B, ⊥ < s ∧ s ≤ q ∧
      ∃ f : S → Y j, SectionEmbed s D (T j) f

theorem EqValue.change (D : EqValue B G) {x x' y y' : G} {p : B}
    (hx : p ≤ D.eq x x') (hy : p ≤ D.eq y y') :
    p ⊓ D.eq x y = p ⊓ D.eq x' y' := by
  have one (a b c d : G) (ha : p ≤ D.eq a b) (hc : p ≤ D.eq c d) :
      p ⊓ D.eq a c ≤ p ⊓ D.eq b d := by
    rw [D.symm a b] at ha
    refine le_inf inf_le_left ?_
    exact (le_inf ((le_inf (inf_le_left.trans ha) inf_le_right).trans (D.trans b a c))
      (inf_le_left.trans hc)).trans (D.trans b c d)
  exact le_antisymm (one _ _ _ _ hx hy)
    (one _ _ _ _ (hx.trans_eq (D.symm _ _)) (hy.trans_eq (D.symm _ _)))

theorem EqValue.commute (D : EqValue B G) {x x' y y' : G} {p : B}
    (hx : p ≤ D.eq x x') (hy : p ≤ D.eq y y') :
    p ⊓ D.eq (x*y) (y*x) = p ⊓ D.eq (x'*y') (y'*x') :=
  D.change ((le_inf hx hy).trans (D.mul _ _ _ _)) ((le_inf hy hx).trans (D.mul _ _ _ _))

def EqValue.power (D : EqValue B G) {X : Type u} (S : Subgroup (X → G)) : EqValue B S where
  eq a b := ⨅ i, D.eq (a.val i) (b.val i)
  refl _ := top_unique (le_iInf fun _ => (D.refl _).ge)
  symm _ _ := iInf_congr fun _ => D.symm _ _
  trans _ _ _ := le_iInf fun i =>
    (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans (D.trans _ _ _)
  mul _ _ _ _ := le_iInf fun i =>
    (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans (D.mul _ _ _ _)
  inv _ _ := le_iInf fun i => (iInf_le _ i).trans (D.inv _ _)

theorem power_models {D : EqValue B G} {X : Type u} {V : ℕ → B} {p : B}
    (hm : SectionModels p V D) (S : Subgroup (X → G)) : SectionModels p V (D.power S) := by
  intro e v
  refine le_iInf fun i => ?_
  let m : S →* G := (Pi.evalMonoidHom (fun _ : X => G) i).comp S.subtype
  change _ ≤ D.eq (m (e.1.eval v)) (m (e.2.eval v))
  rw [GroupWord.eval_map,GroupWord.eval_map]
  exact hm _ _
end IU1639
