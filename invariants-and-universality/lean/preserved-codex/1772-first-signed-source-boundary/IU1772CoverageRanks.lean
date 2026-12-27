import IU1772CoverageFinite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! The first n points of an ordered ground subset are selected by
bounded Separation using solutions on initial segments in the internal power set.
No choice of an external sequence is inserted into the ground. -/

def AboveEarlier (a f i y : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ w ∈ a, pair j w ∈ f → w ∈ y

def LeastNext (a f i y : ZFSet.{u}) :=
  AboveEarlier a f i y ∧ ∀ w ∈ y, w ∈ a → ¬ AboveEarlier a f i w

def CorrectBefore (a f i : ZFSet.{u}) :=
  ∀ j ∈ i, ∀ w ∈ a, pair j w ∈ f ↔ LeastNext a f j w

def ranks (n a Y : ZFSet.{u}) :=
  pairSep (fun i y => ∃ f ∈ Y, CorrectBefore a f i ∧ LeastNext a f i y) n a

section
variable {A : Type (u+1)} {ctx : Env M A} {d l m s : A → ZFSet.{u}} (W : Space M)
include W

def aboveTest (ha : Slot ctx d) (hf : Slot ctx l) (hi : Slot ctx m) (hy : Slot ctx s) :
    Test ctx (fun v => AboveEarlier (d v) (l v) (m v) (s v)) :=
  Test.every W hi (Test.every W ha.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).imp (Test.mem Slot.new hy.up.up)))

def leastTest (ha : Slot ctx d) (hf : Slot ctx l) (hi : Slot ctx m) (hy : Slot ctx s) :
    Test ctx (fun v => LeastNext (d v) (l v) (m v) (s v)) :=
  (aboveTest W ha hf hi hy).and (Test.every W hy
    ((Test.mem Slot.new ha.up).imp (aboveTest W ha.up hf.up hi.up Slot.new).not))

def beforeTest (ha : Slot ctx d) (hf : Slot ctx l) (hi : Slot ctx m) :
    Test ctx (fun v => CorrectBefore (d v) (l v) (m v)) :=
  Test.every W hi (Test.every W ha.up
    ((Test.edge W Slot.new.up Slot.new hf.up.up).iff
      (leastTest W ha.up.up hf.up.up Slot.new.up Slot.new)))

theorem ranks_mem (hn : n ∈ M) (ha : a ∈ M) (hy : Y ∈ M) :
    ranks n a Y ∈ M := by
  have v := two ha hy
  exact relation W hn ha v _ (Test.someIn W (parameter v 1).up.up
    ((beforeTest W (parameter v 0).up.up.up Slot.new Slot.new.up.up).and
      (leastTest W (parameter v 0).up.up.up Slot.new Slot.new.up.up Slot.new.up)))
end

theorem next_congr (agree : ∀ j ∈ i, ∀ w ∈ a, pair j w ∈ f ↔ pair j w ∈ g) :
    LeastNext a f i y ↔ LeastNext a g i y := by
  have h (z) : AboveEarlier a f i z ↔ AboveEarlier a g i z :=
    forall_congr' fun j => forall_congr' fun hj => forall_congr' fun w =>
      forall_congr' fun hw => imp_congr (agree j hj w hw) Iff.rfl
  exact and_congr (h _) (forall_congr' fun w => forall_congr' fun _ =>
    forall_congr' fun _ => not_congr (h w))

theorem before_agree (o : OrdinalSet i) (hf : CorrectBefore a f i) (hg : CorrectBefore a g i) :
    ∀ j ∈ i, ∀ w ∈ a, pair j w ∈ f ↔ pair j w ∈ g := by
  intro j
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro hj w hw
    rw [hf j hj w hw,hg j hj w hw]
    exact next_congr fun k hk => ih _ hk (o.1 j hj k hk)

theorem ranks_correct (o : OrdinalSet n) (m : ranks n a Y ∈ Y) :
    CorrectBefore a (ranks n a Y) n := by
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro hi y hy
    have prior : CorrectBefore a (ranks n a Y) i := fun j hj => ih _ hj (o.1 _ hi _ hj)
    refine rel_pair.trans ⟨?_,fun k => ⟨hi,hy,_,m,prior,k⟩⟩
    rintro ⟨_,_,f,_,hf,v⟩
    exact (next_congr (before_agree (o.sub hi) hf prior)).mp v

end MixedBV.Ground.Relative.Native.Signed
end
