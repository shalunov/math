import IU1772QuotientSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def NextPart (Y f g S x : ZFSet.{u}) :=
  ∀ y ∈ Y, pair y x ∈ g → ∃ z ∈ S, pair z y ∈ f

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def partTest (y₀ : Slot ctx y) (f₀ : Slot ctx f) (g₀ : Slot ctx g)
    (s₀ : Slot ctx s) (x₀ : Slot ctx x) :
    Test ctx (fun w => NextPart (y w) (f w) (g w) (s w) (x w)) :=
  Test.every W y₀ ((Test.edge W Slot.new x₀.up g₀.up).imp
    (Test.someIn W s₀.up (Test.edge W Slot.new Slot.new.up f₀.up.up)))
end

theorem fixed_point (W : Space M) (xm : X ∈ M) (ym : Y ∈ M) (fm : f ∈ M) (gm : g ∈ M) :
    ∃ S ∈ M, ∀ x, x ∈ S ↔ x ∈ X ∧ NextPart Y f g S x := by
  obtain ⟨U,pc⟩ := W.power xm
  have v := (((two fm gm).cons ym).cons xm).cons pc.1
  let pref := fun B => ∀ z ∈ X, NextPart Y f g B z → z ∈ B
  obtain ⟨S,sm,r⟩ := select W xm v (d := fun x => ∀ B ∈ U, pref B → x ∈ B)
    (Test.every W (parameter v 0)
      ((Test.every W (parameter v 1).up
        ((partTest W (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up
          Slot.new.up Slot.new).imp (Test.mem Slot.new Slot.new.up))).imp
        (Test.mem input.up Slot.new)))
  have mono {A B : ZFSet.{u}} (s : A ⊆ B) {x} (p : NextPart Y f g A x) :
      NextPart Y f g B x := by
    intro y h k
    obtain ⟨z,l,b⟩ := p y h k
    exact ⟨z,s l,b⟩
  have pre : pref S := by
    intro x h w
    refine (r x).mpr ⟨h,fun B z l => l _ h (mono ?_ w)⟩
    exact fun a k => ((r a).mp k).2 B z l
  have u := ((two fm gm).cons ym).cons sm
  obtain ⟨A,am,k⟩ := select W xm u (partTest W (parameter u 1)
    (parameter u 2) (parameter u 3) (parameter u 0) input)
  have sub : A ⊆ S := fun x h => pre _ ((k x).mp h).1 ((k x).mp h).2
  have l : pref A := fun x h p => (k x).mpr ⟨h,mono sub p⟩
  have au := (pc.2 _).mpr ⟨am,fun z a => ((k z).mp a).1⟩
  exact ⟨S,sm,fun x => ⟨fun h => (k x).mp (((r x).mp h).2 _ au l),
    fun h => pre _ h.1 h.2⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
