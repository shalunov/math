import IU1772SingularsSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Checked (M C x y : ZFSet.{u}) :=
  ∃ F ∈ M, CheckFormula.Valid M C F ∧ pair x y ∈ F

def Filter (M C g : ZFSet.{u}) :=
  ∀ z ∈ M, z ∈ g ↔ ∃ p ∈ C, ∃ a ∈ M, Checked M C p a ∧ z = pair a p

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def validTest (hc : Slot ctx c) (hf : Slot ctx f) :
    Test ctx (fun w => CheckFormula.Valid M (c w) (f w)) :=
  Test.every W hf (Test.ex (Test.ex
    ((Test.pairIs W Slot.new.up Slot.new Slot.new.up.up).and
      ((Test.every W Slot.new.up
        (Test.ex (Test.edge W Slot.new.up Slot.new hf.up.up.up.up.up))).and
        (Test.all ((Test.mem Slot.new Slot.new.up).iff
          (Test.someIn W Slot.new.up.up
            (Test.ex ((Test.edge W Slot.new.up Slot.new hf.up.up.up.up.up.up).and
              (Test.someIn W hc.up.up.up.up.up.up
                (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up.up)))))))))))

def checkedTest (hc : Slot ctx c) (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => Checked M (c w) (x w) (y w)) :=
  Test.ex ((validTest W hc.up Slot.new).and (Test.edge W hx.up hy.up Slot.new))

def filterTest (hc : Slot ctx c) (hg : Slot ctx g) :
    Test ctx (fun w => Filter M (c w) (g w)) :=
  Test.all ((Test.mem Slot.new hg.up).iff (Test.someIn W hc.up
    (Test.ex ((checkedTest W hc.up.up.up Slot.new.up Slot.new).and
      (Test.pairIs W Slot.new Slot.new.up Slot.new.up.up)))))
end

variable (P : InternalForcing M) (B : GroundZF M)
include B in
theorem checked (xm : x ∈ M) : Checked M P.carrier x y ↔ y = checkName P x := by
  have b := B.basic.checkFragment P
  constructor
  · rintro ⟨F,_,k,m⟩
    exact (CheckFormula.entry P (CheckFormula.correct P b.toGroundBase k) m).1
  intro l
  obtain ⟨F,m,k⟩ := checkGraph P b xm
  exact ⟨F,m,k.1,l ▸ CheckFormula.canonical P b.toGroundBase k⟩

include B in
theorem filter (gm : g ∈ M) : Filter M P.carrier g ↔ g = genericName P := by
  have b := B.basic.checkFragment P
  have r (z) : z ∈ genericName P ↔ ∃ p ∈ P.carrier, ∃ a ∈ M,
      Checked M P.carrier p a ∧ z = pair a p := by
    rw [mem_genericName]
    constructor
    · rintro ⟨p,l,k⟩
      have pm := P.down P.carrier_mem l
      exact ⟨p,l,_,checkName_mem P b pm,(checked P B pm).mpr rfl,k⟩
    rintro ⟨p,l,a,_,q,k⟩
    exact ⟨_,l,by rw [k,(checked P B (P.down P.carrier_mem l)).mp q]⟩
  refine ⟨fun h => ?_,fun h _ _ => h.symm ▸ r _⟩
  ext z
  exact ⟨fun l => (r _).mpr ((h _ (P.down gm l)).mp l),
    fun l => (h _ (P.down (genericName_mem P b) l)).mpr ((r _).mp l)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
