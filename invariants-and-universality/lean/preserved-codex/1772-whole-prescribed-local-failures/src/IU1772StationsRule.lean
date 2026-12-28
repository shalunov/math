import IU1772StationsSize
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Face (t y z : ZFSet.{u}) := ∀ x ∈ t, x ∈ z ↔ x ∈ y

def Remembers (U t i f y : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ a ∈ U, pair j a ∈ f → ∀ z ∈ t, Face t a z → z ∈ y

def Follows (U t i f y : ZFSet.{u}) :=
  (∀ x ∈ U, Past U i f x → x ∈ y) ∧
    ((LimitIndex i ∧ ∀ x ∈ y, Past U i f x) ∨
     (¬LimitIndex i ∧ f ∈ y ∧ i ⊆ y ∧ Remembers U t i f y))

def Station (N n t U R X T j i f y : ZFSet.{u}) :=
  y ⊆ U ∧ Below N y n ∧ Model U R X y ∧ Follows U t i f y ∧
  ∃ z ∈ t, Face t y z ∧ (LimitIndex i ∨ pair j z ∈ T)

section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d e f g h i j k : α → ZFSet.{u}} (W : Space N)
include W
def faceTest (ht : Slot ctx a) (hy : Slot ctx b) (hz : Slot ctx c) :
    Test ctx (fun v => Face (a v) (b v) (c v)) :=
  Test.every W ht ((Test.mem Slot.new hz.up).iff (Test.mem Slot.new hy.up))

def rememberTest (hu : Slot ctx a) (ht : Slot ctx b) (hi : Slot ctx i)
    (hf : Slot ctx f) (hy : Slot ctx c) :
    Test ctx (fun v => Remembers (a v) (b v) (i v) (f v) (c v)) :=
  Test.every W hi (Test.every W hu.up ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
    (Test.every W ht.up.up ((faceTest W ht.up.up.up Slot.new.up Slot.new).imp
      (Test.mem Slot.new hy.up.up.up)))))

def followsTest (hu : Slot ctx a) (ht : Slot ctx b) (hi : Slot ctx i)
    (hf : Slot ctx f) (hy : Slot ctx c) :
    Test ctx (fun v => Follows (a v) (b v) (i v) (f v) (c v)) :=
  (Test.every W hu ((pastTest W hu.up hi.up hf.up Slot.new).imp (Test.mem Slot.new hy.up))).and
    (((limitTest W hi).and (Test.every W hy (pastTest W hu.up hi.up hf.up Slot.new))).or
      ((limitTest W hi).not.and ((Test.mem hf hy).and
        ((subTest W hi hy).and (rememberTest W hu ht hi hf hy)))))

def stationTest (hn : Slot ctx d) (ht : Slot ctx b) (hu : Slot ctx a) (hr : Slot ctx e)
    (hx : Slot ctx g) (hT : Slot ctx h) (hj : Slot ctx j) (hi : Slot ctx i)
    (hf : Slot ctx f) (hy : Slot ctx c) :
    Test ctx (fun v => Station N (d v) (b v) (a v) (e v) (g v) (h v) (j v) (i v) (f v) (c v)) :=
  (subTest W hy hu).and ((Test.Below W hy hn).and ((modelTest W hu hr hx hy).and
    ((followsTest W hu ht hi hf hy).and (Test.someIn W ht
      ((faceTest W ht.up hy.up Slot.new).and
        ((limitTest W hi.up).or (Test.edge W hj.up Slot.new hT.up)))))))
end

theorem station_defined (W : Space N) (nm : n ∈ N) (tm : t ∈ N) (um : U ∈ N)
    (rm : R ∈ N) (xm : X ∈ N) (m : T ∈ N) (jm : j ∈ N) :
    Defined N t U (Station N n t U R X T j) := by
  intro A am
  have v := (((((two m jm).cons xm).cons rm).cons um).cons tm).cons nm
  exact relation W (W.prod tm am) um v _
    (splitTest W Slot.new.up (fun w i f => Station N n t U R X T j i f w.1)
      (stationTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up
        (parameter v 5).up.up.up.up (parameter v 6).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end
