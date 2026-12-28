import IU1772JumpsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def CutCarrier (M U A j C : ZFSet.{u}) :=
  ∀ p ∈ M, p ∈ C ↔ IsFunc j U p ∧ Sub p A

def Tables (M n C X : ZFSet.{u}) :=
  ∀ y ∈ M, y ∈ X ↔ ∀ z ∈ y, z ∈ prod n C

def Address (M V U A r i f : ZFSet.{u}) :=
  ∃ j ∈ M, Step i j ∧ ∃ n ∈ r, pair i n ∈ V ∧
    ∃ C ∈ M, CutCarrier M U A j C ∧ ∃ X ∈ M, Tables M n C X ∧ Injects X r f

section
variable {α : Type (u+1)} {ctx : Env M α}
    {x₁ x₂ x₃ x₄ x₅ x₆ : α → ZFSet.{u}} (W : Space M)
include W
def carrierTest (a : Slot ctx x₁) (b : Slot ctx x₂) (c : Slot ctx x₃) (d : Slot ctx x₄) :
    Test ctx (fun v => CutCarrier M (x₁ v) (x₂ v) (x₃ v) (x₄ v)) :=
  Test.all ((Test.mem Slot.new d.up).iff
    ((Test.func W c.up a.up Slot.new).and (Test.Sub W Slot.new b.up)))

def tablesTest (a : Slot ctx x₁) (b : Slot ctx x₂) (c : Slot ctx x₃) :
    Test ctx (fun v => Tables M (x₁ v) (x₂ v) (x₃ v)) :=
  Test.all ((Test.mem Slot.new c.up).iff
    (Test.every W Slot.new (Test.prod W a.up.up b.up.up Slot.new)))

def addressTest (v : Slot ctx x₁) (u : Slot ctx x₂) (a : Slot ctx x₃)
    (r : Slot ctx x₄) (i : Slot ctx x₅) (f : Slot ctx x₆) :
    Test ctx (fun w => Address M (x₁ w) (x₂ w) (x₃ w) (x₄ w) (x₅ w) (x₆ w)) :=
  Test.ex ((Test.Step W i.up Slot.new).and (Test.someIn W r.up
    ((Test.edge W i.up.up Slot.new v.up.up).and (Test.ex
      ((carrierTest W u.up.up.up a.up.up.up Slot.new.up.up Slot.new).and
        (Test.ex ((tablesTest W Slot.new.up.up Slot.new.up Slot.new).and
          (Test.inj W Slot.new r.up.up.up.up f.up.up.up.up))))))))
end

theorem read_carrier (W : Space M) (cm : C ∈ M) :
    CutCarrier M U A j C ↔ C = Native.graphs M j U A := by
  constructor
  · intro k
    apply ZFSet.ext
    intro p
    rw [graph_iff]
    constructor
    · intro m
      have a := W.down cm m
      exact ⟨a,((k _ a).mp m).1,fun _ v => ((k _ a).mp m).2 _ v⟩
    exact fun v => (k _ v.1).mpr ⟨v.2.1,fun _ m => v.2.2 m⟩
  rintro rfl p m
  rw [graph_iff]
  exact ⟨fun v => ⟨v.2.1,fun _ u => v.2.2 u⟩,fun v => ⟨m,v.1,fun _ u => v.2 _ u⟩⟩

theorem read_tables (W : Space M) (xm : X ∈ M) :
    Tables M n C X ↔ Pow M (prod n C) X := by
  constructor
  · intro k
    exact ⟨xm,fun _ => ⟨fun m => ⟨W.down xm m,fun _ u => (k _ (W.down xm m)).mp m _ u⟩,
      fun m => (k _ m.1).mpr (fun _ u => m.2 u)⟩⟩
  intro p y m
  exact ⟨fun u _ l => ((p.2 y).mp u).2 l,fun u => (p.2 y).mpr ⟨m,fun _ l => u _ l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end
