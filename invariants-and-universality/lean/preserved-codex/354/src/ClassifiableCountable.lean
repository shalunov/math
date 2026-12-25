import ClassifiableJump
import CountableSmooth
import HostPower

/-! Lines 447–451 of pins:classifiable.
The class enumeration also supplies the hypothesis of the public
Pins.countable_smooth theorem. Its range-hit readout is used directly
for the self-arrow, with exactly the same jump relation. -/
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory Filter Cardinal

universe u
variable {X : Type u} [MeasurableSpace X] (F : Setoid X)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    [Countable (Quotient F)] [Infinite (Quotient F)]
include mF

theorem countable_virtual_catalogue : Pins.vCard.{0,u} F ≤ ℵ₀ := by
  obtain ⟨c,r,_,_,sec,red,m⟩ := class_index F mF
  let rep (i : ℕ) : Pins.Virtual.{0,u} F := Pins.groundName F (r i)
  have sep (i j) (h : Pins.Eqv F (rep i).t (rep j).t) : i = j := by
    obtain ⟨_,eq⟩ := h.exists
    exact (sec i).symm.trans (((red (r i) (r j)).mp eq).trans (sec j))
  have total (a : Pins.Virtual.{0,u} F) : ∃ i, Pins.Eqv F a.t (rep i).t := by
    have each (i : ℕ) : ∃ b : Prop, ∀ᶠ z in Pins.gen a.P, c (a.t z) = i ↔ b := by
      have nice : Pins.Nice (fun z => c (a.t z) = i) := a.name _ (m i).1
      apply nice.ground
      filter_upwards [a.stable] with z h
      exact fun e => ((red _ _).mp h).symm.trans e
    choose b hb using each
    have all := eventually_countable_forall.mpr hb
    obtain ⟨z,hz⟩ := all.exists
    let i := c (a.t z)
    have fixed : ∀ᶠ w in Pins.gen a.P, F.r (a.t w) (r i) := by
      filter_upwards [all] with w hw
      exact (red (a.t w) (r i)).mpr (((hw i).mpr ((hz i).mp rfl)).trans (sec i).symm)
    exact ⟨i,Pins.gen_fst.eventually fixed⟩
  let cat : Pins.Catalogue.{0,u} F := ⟨ℕ,rep,sep,total⟩
  rw [cat.v_eq mF]
  exact Cardinal.mk_nat.le

theorem power_countable_bireduction : BireducesCantor (hostPower F) := by
  obtain ⟨c,r,mc,_,sec,red,_⟩ := class_index F mF
  obtain ⟨f,mf,hf⟩ := power_code c mc
  refine ⟨⟨f,mf,fun a b => (forall_congr' fun i => red (a i) (b i)).trans (hf a b)⟩,
    ⟨bitList r,bitList_measurable r,fun x y => ⟨?_,fun h => h ▸ (hostPower F).refl _⟩⟩⟩
  intro h
  exact (jump_reserved_bits F c r sec red x y).mp
    ⟨fun i => ⟨i,h i⟩,fun i => ⟨i,F.symm (h i)⟩⟩

theorem countable_classifiable_case [StandardBorelSpace X] :
    BireducesCantor (hostJump F) ∧ BireducesCantor (hostPower F) ∧
    BorelHostArrow (hostJump F) (hostJump F) ∧
    BorelHostArrow (hostJump F) F ∧ BorelHostArrow (hostJump F) (hostPower F) := by
  have j := jump_countable_bireduction F mF
  have p := power_countable_bireduction F mF
  obtain ⟨e,me,he⟩ := j.2
  obtain ⟨d,md,hd⟩ := (Pins.countable_smooth mF (countable_virtual_catalogue F mF)).2
  obtain ⟨f,mf,hf⟩ := p.1
  exact ⟨j,p,arrow_via_cantor _ _ e me he d md hd,
    countable_jump_base_arrow F mF,arrow_via_cantor _ _ e me he f mf hf⟩

#print axioms countable_virtual_catalogue
#print axioms power_countable_bireduction
#check countable_classifiable_case
#print axioms countable_classifiable_case
end InvariantsUniversality.HomogeneousHost
