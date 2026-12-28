import IU1772ThinProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def LimitIndex (i : ZFSet.{u}) := (∃ j, j ∈ i) ∧ High i i
def Candidate (t A i F y : ZFSet.{u}) :=
  AboveEarlier t F i y ∧ (LimitIndex i ∨ y ∈ A)
def RuleAt (t A i F y : ZFSet.{u}) :=
  Candidate t A i F y ∧ ∀ x ∈ y, ¬Candidate t A i F x

def SequenceOn (t A F : ZFSet.{u}) :=
  IsFunc t t F ∧ ∀ i ∈ t, ∀ y ∈ t, pair i y ∈ F → RuleAt t A i F y

section
variable {α : Type (u+1)} {ctx : Env M α} {a f i y t : α → ZFSet.{u}} (W : Space M)
include W
def limitTest (hi : Slot ctx i) : Test ctx (fun w => LimitIndex (i w)) := by
  apply ((Test.someIn W hi (Test.eq Slot.new Slot.new)).and
    (Test.every W hi (Test.someIn W hi.up (Test.mem Slot.new.up Slot.new)))).iff_of
  intro v _
  exact and_congr ⟨fun ⟨x,k,_⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,k,rfl⟩⟩ Iff.rfl

def candidateTest (ht : Slot ctx t) (ha : Slot ctx a) (hi : Slot ctx i)
    (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun v => Candidate (t v) (a v) (i v) (f v) (y v)) :=
  (aboveTest W ht hf hi hy).and ((limitTest W hi).or (Test.mem hy ha))

def ruleTest (ht : Slot ctx t) (ha : Slot ctx a) (hi : Slot ctx i)
    (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun v => RuleAt (t v) (a v) (i v) (f v) (y v)) :=
  (candidateTest W ht ha hi hf hy).and (Test.every W hy
    (candidateTest W ht.up ha.up hi.up hf.up Slot.new).not)

def sequenceTest (ht : Slot ctx t) (ha : Slot ctx a) (hf : Slot ctx f) :
    Test ctx (fun v => SequenceOn (t v) (a v) (f v)) :=
  (Test.func W ht ht hf).and (Test.every W ht (Test.every W ht.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).imp
      (ruleTest W ht.up.up ha.up.up Slot.new.up hf.up.up Slot.new))))
end

theorem rule_def (W : Space N) (ht : t ∈ N) (ha : A ∈ N) :
    Defined N t t (RuleAt t A) := by
  intro X hx
  have v := two ht ha
  exact relation W (W.prod ht hx) ht v _
    (splitTest W Slot.new.up (fun w i f => RuleAt t A i f w.1)
      (ruleTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))

theorem agree_rule (h : ∀ j ∈ i, ∀ w ∈ t, pair j w ∈ F ↔ pair j w ∈ g) :
    RuleAt t A i F y ↔ RuleAt t A i g y := by
  have eq (x) : Candidate t A i F x ↔ Candidate t A i g x :=
    and_congr ⟨fun p j l v k q => p j l v k ((h _ l _ k).mpr q),
      fun p j l v k q => p j l v k ((h _ l _ k).mp q)⟩ Iff.rfl
  exact and_congr (eq y) (forall_congr' fun x => forall_congr' fun _ => not_congr (eq x))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
