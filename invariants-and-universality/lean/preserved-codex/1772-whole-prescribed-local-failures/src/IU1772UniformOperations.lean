import IU1772UniformCompile
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def Same (U v x y : ZFSet.{u}) := ∃ a ∈ U, pair x a ∈ v ∧ pair y a ∈ v
def Member (U v x y : ZFSet.{u}) :=
  ∃ a ∈ U, ∃ b ∈ U, pair x a ∈ v ∧ pair y b ∈ v ∧ a ∈ b
def Effect (O U A S v l x y : ZFSet.{u}) :=
  (l = num 0 ∧ Same U v x y) ∨
  (l = num 1 ∧ Member U v x y) ∨
  (l = num 2 ∧ pair x v ∈ S ∧ pair y v ∈ S) ∨
  (l = num 3 ∧ pair x v ∉ S) ∨
  (l = num 4 ∧ Bind O U A S v x)
def Eval (O U A F S i v : ZFSet.{u}) :=
  ∃ l ∈ O, ∃ x ∈ O, ∃ y ∈ O, pair i (ins l x y) ∈ F ∧ Good i l x y ∧ Effect O U A S v l x y

section
variable {α : Type (u+1)} {ctx : Env N α} {a b f g i j x y l : α → ZFSet.{u}}
variable (W : Space N)
include W
def sameTest (hu : Slot ctx b) (hv : Slot ctx j) (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => Same (b w) (j w) (x w) (y w)) :=
  Test.someIn W hu ((Test.edge W hx.up Slot.new hv.up).and (Test.edge W hy.up Slot.new hv.up))

def memberTest (hu : Slot ctx b) (hv : Slot ctx j) (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => Member (b w) (j w) (x w) (y w)) :=
  Test.someIn W hu (Test.someIn W hu.up
    ((Test.edge W hx.up.up Slot.new.up hv.up.up).and
     ((Test.edge W hy.up.up Slot.new hv.up.up).and (Test.mem Slot.new.up Slot.new))))

def effectTest (r : labels ctx) (ho : Slot ctx a) (hu : Slot ctx b)
    (ha : Slot ctx f) (hs : Slot ctx g) (hv : Slot ctx j) (hl : Slot ctx l)
    (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => Effect (a w) (b w) (f w) (g w) (j w) (l w) (x w) (y w)) :=
  ((Test.eq hl (r 0)).and (sameTest W hu hv hx hy)).or
    (((Test.eq hl (r 1)).and (memberTest W hu hv hx hy)).or
      (((Test.eq hl (r 2)).and ((Test.edge W hx hv hs).and (Test.edge W hy hv hs))).or
        (((Test.eq hl (r 3)).and (Test.edge W hx hv hs).not).or
          ((Test.eq hl (r 4)).and (bindTest W (r 0) ho hu ha hs hv hx)))))

variable {d : α → ZFSet.{u}}
def evalTest (r : labels ctx) (ho : Slot ctx a) (hu : Slot ctx b)
    (ha : Slot ctx f) (hf : Slot ctx d) (hs : Slot ctx g) (hi : Slot ctx i) (hv : Slot ctx j) :
    Test ctx (fun w => Eval (a w) (b w) (f w) (d w) (g w) (i w) (j w)) :=
  Test.someIn W ho (Test.someIn W ho.up (Test.someIn W ho.up.up
    ((instTest W hf.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
     ((goodTest r.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up Slot.new).and
       (effectTest W r.up.up.up ho.up.up.up hu.up.up.up ha.up.up.up hs.up.up.up
        hv.up.up.up Slot.new.up.up Slot.new.up Slot.new)))))
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
