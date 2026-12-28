import IU1772UniformAssignments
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


def Pushes (O U v x w : ZFSet.{u}) :=
  ∀ i ∈ O, ∀ y ∈ U, pair i y ∈ w ↔ Shift O v x i y

theorem push_iff (e : Envs N O U A) (ow : w ∈ A) :
    Pushes O U v x w ↔ w = prepend O U v x := by
  constructor
  · intro p
    refine ZFSet.ext fun z => ⟨?_,?_⟩
    · intro l
      obtain ⟨i,a,y,b,rfl⟩ := mem_prod.mp (((e.2 _).mp ow).2.1 l)
      exact rel_pair.mpr ⟨a,b,(p i a y b).mp l⟩
    intro l
    obtain ⟨i,a,y,b,rfl⟩ := mem_prod.mp (rel_sub l)
    exact (p i a y b).mpr (rel_pair.mp l).2.2
  rintro rfl i hi y hy
  exact rel_pair.trans ((and_iff_right hi).trans (and_iff_right hy))

theorem has_push (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (ov : v ∈ A) (xu : x ∈ U) :
    ∃ w ∈ A, Pushes O U v x w := by
  obtain ⟨a,r⟩ := e.read o ov
  obtain ⟨vm,fn⟩ := (e.2 _).mp ov
  have u := (e.2 _).mpr ⟨prepend_mem W o om um vm (W.down um xu),(prepend_spec o fn r xu).1⟩
  exact ⟨_,u,(push_iff e u).mpr rfl⟩

theorem push_stores (o : Digits O) (e : Envs N O U A) (ov : v ∈ A) (ow : w ∈ A)
    (xu : x ∈ U) {a : Nat → ZFSet.{u}} (r : Stores v a) (p : Pushes O U v x w) :
    Stores w (push x a) := by
  rw [(push_iff e ow).mp p]
  exact (prepend_spec o ((e.2 _).mp ov).2 r xu).2

section
variable {α : Type (u+1)} {ctx : Env N α} {a b f g i : α → ZFSet.{u}} (W : Space N)
include W
def pushesTest (z : Slot ctx (fun _ => num 0)) (ho : Slot ctx a) (hu : Slot ctx b)
    (hv : Slot ctx f) (hx : Slot ctx i) (hw : Slot ctx g) :
    Test ctx (fun v => Pushes (a v) (b v) (f v) (i v) (g v)) :=
  Test.every W ho (Test.every W hu.up
    ((Test.edge W Slot.new.up Slot.new hw.up.up).iff
      (((Test.eq Slot.new.up z.up.up).and (Test.eq Slot.new hx.up.up)).or
        (Test.someIn W ho.up.up
          ((Test.Step W Slot.new Slot.new.up.up).and
            (Test.edge W Slot.new Slot.new.up hv.up.up.up))))))
end

def Bind (O U A S v i : ZFSet.{u}) :=
  ∃ x ∈ U, ∃ w ∈ A, Pushes O U v x w ∧ pair i w ∈ S

section
variable {α : Type (u+1)} {ctx : Env N α} {a b f g i j : α → ZFSet.{u}} (W : Space N)
include W
def bindTest (z : Slot ctx (fun _ => num 0)) (ho : Slot ctx a) (hu : Slot ctx b)
    (ha : Slot ctx f) (hs : Slot ctx g) (hv : Slot ctx i) (hi : Slot ctx j) :
    Test ctx (fun v => Bind (a v) (b v) (f v) (g v) (i v) (j v)) :=
  Test.someIn W hu (Test.someIn W ha.up
    ((pushesTest W z.up.up ho.up.up hu.up.up hv.up.up Slot.new.up Slot.new).and
      (Test.edge W hi.up.up Slot.new hs.up.up)))
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
