import IU1772HullLevels
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


abbrev Assignment := Nat → ZFSet.{u} → Prop

def Truth (U : ZFSet.{u}) (v : Assignment.{u}) : Sentence → Prop
  | .eq i j => ∃ x ∈ U, v i x ∧ v j x
  | .mem i j => ∃ x ∈ U, ∃ y ∈ U, v i x ∧ v j y ∧ x ∈ y
  | .conj a b => Truth U v a ∧ Truth U v b
  | .neg a => ¬Truth U v a
  | .ex a => ∃ x ∈ U, Truth U (push (fun y => y = x) v) a

theorem truth_iff (φ : Sentence) (v : Assignment.{u}) (w : Nat → ZFSet.{u}) (ok : Params U w)
    (read : ∀ i, ∀ x ∈ U, v i x ↔ x = w i) : Truth U v φ ↔ Holds U w φ := by
  induction φ generalizing w v with
  | eq i j =>
    exact ⟨fun ⟨x,h,k,l⟩ => ((read _ _ h).mp k).symm.trans ((read _ _ h).mp l),
      fun e => ⟨_,ok i,(read _ _ (ok i)).mpr rfl,(read _ _ (ok i)).mpr e⟩⟩
  | mem i j =>
    constructor
    · rintro ⟨x,h,y,k,a,b,l⟩
      rw [(read _ _ h).mp a,(read _ _ k).mp b] at l
      exact l
    intro e
    exact ⟨_,ok i,_,ok j,(read _ _ (ok i)).mpr rfl,(read _ _ (ok j)).mpr rfl,e⟩
  | conj _ _ l r => exact and_congr (l _ _ ok read) (r _ _ ok read)
  | neg _ l => exact not_congr (l _ _ ok read)
  | ex a l =>
    rw [Truth,Holds]
    apply exists_congr
    intro x
    apply and_congr_right
    intro h
    apply l _ _ (Params.cons ok h)
    rintro (_|i)
    · exact fun _ _ => Iff.rfl
    exact read i

variable {α : Type (u+1)} {c : Env N α}

inductive Ref (c : Env N α) : (α → ZFSet.{u} → Prop) → Type (u+1)
  | var {x : α → ZFSet.{u}} : Slot c x → Ref c (fun w y => y = x w)
  | graph {x f : α → ZFSet.{u}} : Slot c x → Slot c f →
      Ref c (fun w y => pair (x w) y ∈ f w)

def Ref.up {r : α → ZFSet.{u} → Prop} (h : Ref c r) :
    Ref c.more (fun w => r w.2) := by
  cases h with
  | var x => exact .var x.up
  | graph x f => exact .graph x.up f.up

def Ref.test (W : Space N) {r : α → ZFSet.{u} → Prop} {y : α → ZFSet.{u}}
    (h : Ref c r) (k : Slot c y) : Test c (fun w => r w (y w)) := by
  cases h with
  | var x => exact Test.eq k x
  | graph x f => exact Test.edge W x k f

def satisfaction (W : Space N) (φ : Sentence) {U : α → ZFSet.{u}}
    (hu : Slot c U) {v : α → Assignment.{u}} (r : ∀ i, Ref c (fun w => v w i)) :
    Test c (fun w => Truth (U w) (v w) φ) := by
  induction φ generalizing α with
  | eq i j =>
    exact Test.someIn W hu ((Ref.test W (r i).up Slot.new).and (Ref.test W (r j).up Slot.new))
  | mem i j =>
    exact Test.someIn W hu (Test.someIn W hu.up
      ((Ref.test W (r i).up.up Slot.new.up).and
        ((Ref.test W (r j).up.up Slot.new).and (Test.mem Slot.new.up Slot.new))))
  | conj _ _ l p => exact (l hu r).and (p hu r)
  | neg _ l => exact (l hu r).not
  | ex _ l =>
    refine Test.someIn W hu (l hu.up (v := fun w => push (fun y => y = w.1) (v w.2)) ?_)
    rintro (_|i)
    · exact .var Slot.new
    exact (r i).up

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
