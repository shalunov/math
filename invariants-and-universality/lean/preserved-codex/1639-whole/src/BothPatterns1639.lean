import PatternPassage1639

/-! Actual realizations by conjugation powers and by the exponent-three
cube groups. The active equations are checked on their own pieces. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

variable {D : EqValue B G} {V : ℕ → B} {t : Bool} {τ : Cardinal.{0}} {L : Ladder}

theorem rep_guest (hm : SectionModels p V D) (x y : G)
    (hn : p ⊓ D.eq ⁅⁅x,y⁆,y⁆ 1 = ⊥) : Guest repeated p V := by
  intro f
  let A : Subgroup (Run f → G) := ⊤
  let b (i : Tag) (k : Fin 5) : A := ⟨Conjugation.tuple f x y i k,Subgroup.mem_top _⟩
  let Z (r : B) := Run f → (con r D).Quotient
  let ev (r : B) : A →* Z r := MonoidHom.mk' (fun a i => (con r D).mk' (a.val i))
    (fun _ _ => funext fun _ => map_mul _ _ _)
  refine ⟨⟨A,inferInstance,D.power A,power_models hm A,b,Z,fun _ => inferInstance,ev,
    fun r _ _ a c => ?_,fun r hr hrp => ?_⟩⟩
  · rw [funext_iff]
    exact (forall_congr' fun j => project_eq r D (a.val j) (c.val j)).trans le_iInf_iff.symm
  let v := (con r D).mk'
  have he : ⁅⁅v x,v y⁆,v y⁆ ≠ 1 :=
    fun h => separates hr hrp hn ((project_triple r D x y y).mp h)
  have hv : (fun i => ev r ∘ b i) = Conjugation.tuple f (v x) (v y) := by
    funext i k j
    change v (Conjugation.tuple f x y i k j) = _
    fin_cases k <;> simp [Conjugation.tuple,apply_ite] <;> split_ifs <;> simp_all
  rw [hv]
  exact Conjugation.realize f _ _ he

theorem exc_guest (hm : SectionModels p V D) (he : ∀ x y : G, p ≤ D.eq ⁅⁅x,y⁆,y⁆ 1)
    (x y z : G) (hn : p ⊓ D.eq ⁅⁅x,y⁆,z⁆ 1 = ⊥) : Guest exceptional p V := by
  intro f
  let A := Cube.Element F3.{0} f
  have ha : GroupModels (active p V) A :=
    cube_laws hm he x y z hn Cube.Element.repeated_mathlib Cube.Element.power_three
  refine ⟨⟨A,inferInstance,checked B A,checked_models ha,Cube.Element.tuple f F3,
    fun _ => A,fun _ => inferInstance,fun _ => MonoidHom.id _,fun _ hr _ a b => ?_,
    fun _ _ _ => Cube.Element.realize f F3⟩⟩
  exact ⟨fun e => le_top.trans (bit_pos (show a=b from e)).ge,fun h => same_bit h hr⟩

theorem must_be_two (r : Reflects B L) (ht : Thin K B) (hs : Separated B Rung Theta)
    (hf : Family t p K V τ) (hτ : τ < Theta)
    (X : Fiber K B) (hp : X.p ≤ p) (hm : X.p ≤ modelTest V X.A) :
    X.p ≤ modelTest (twoCode _) X.A := by
  have noGuest {n : ℕ} {S : System n} {b : B} (hb : ⊥ < b) (h : b ≤ X.p)
      (g : Guest S b V) : False := by
    obtain ⟨J,hJ,F,ha⟩ := accepts hb (hf.restrict (h.trans hp))
    exact hτ.not_ge ((boundary_count g ha r ht hs).trans_eq hJ)
  have law (b : B) (h : b ≤ X.p) : SectionModels b V X.congruence :=
    fun e v => (inf_le_inf_right _ h).trans (X.models hm e v)
  have rep (x y : X.Point) : X.p ≤ X.congruence.eq ⁅⁅x,y⁆,y⁆ 1 := by
    by_contra hn
    exact noGuest (positive_difference hn) inf_le_left (rep_guest (law _ inf_le_left)
      x y (by rw [inf_assoc,compl_inf_eq_bot,inf_bot_eq]))
  apply force_two
  intro x y z
  by_contra hn
  exact noGuest (positive_difference hn) inf_le_left (exc_guest (law _ inf_le_left)
    (fun a b => inf_le_left.trans (rep a b)) x y z
    (by rw [inf_assoc,compl_inf_eq_bot,inf_bot_eq]))

theorem last_lower (r : Reflects B L) (ht : Thin K B) (hs : Separated B Rung Theta)
    (hn : ⊥ < p ⊓ failsTwo K V) (hf : Family t p K V τ) : Theta ≤ τ := by
  by_contra! hτ
  apply hn.not_ge
  unfold failsTwo
  rw [inf_iSup_eq]
  apply iSup_le
  intro A
  let z := p ⊓ (modelTest V A ⊓ (modelTest (twoCode _) A)ᶜ)
  have hm : z ≤ modelTest V A := inf_le_right.trans inf_le_left
  let X : Fiber K B := ⟨A,z,hm.trans inf_le_left,slot_nonempty second_regular.aleph0_le⟩
  have he := must_be_two r ht hs hf hτ X inf_le_left hm
  exact (le_inf he (inf_le_right.trans inf_le_right)).trans_eq inf_compl_eq_bot

end IU1639.NamedGroup.Successive
