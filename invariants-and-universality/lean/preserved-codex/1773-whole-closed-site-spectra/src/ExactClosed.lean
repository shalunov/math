import ExactNames

/-! A formula over the very same membership ground for the right side of
the printed corollary. Its interpretation is the ordinal order topology. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}


def Points (δ : Ordinal.{u}) (X : ZFSet.{u}) := {i : Set.Iic δ | ord i.val ∈ X}

theorem encode_points (h : X ⊆ through (ord δ)) : closedSet (Points δ X) = X := by
  ext x
  constructor
  · intro m
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
    exact i.property
  · intro m
    obtain ⟨i,rfl⟩ := through_iff.mp (h m)
    exact (set_decode _ _).mpr m

theorem closed_inside (C : Set (Set.Iic δ)) : closedSet C ⊆ through (ord δ) := by
  intro x h
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
  exact through_iff.mpr ⟨i.val,rfl⟩

theorem closed_injective {C C' : Set (Set.Iic δ)} (h : closedSet C = closedSet C') :
    C = C' := by
  ext i
  rw [← set_decode C i,← set_decode C' i,h]

theorem meets_iff (i : Set.Iic δ) :
    Approaches (closedSet C) (ord i.val) ↔ AccPt i (Filter.principal C) := by
  rw [subspace,reaches_iff]
  constructor
  · rintro ⟨⟨y,hy,_⟩,h⟩
    obtain ⟨a,ha,_⟩ := element hy
    refine ⟨bot_le.trans_lt ha,?_⟩
    intro b hb
    obtain ⟨z,zi,zc,bz⟩ := h _ (order_code.mpr hb)
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp zc
    exact ⟨_,⟨t.val,t.property,rfl⟩,order_code.mp bz,order_code.mp zi⟩
  · rintro ⟨pos,h⟩
    refine ⟨⟨_,order_code.mpr pos,rfl⟩,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := element hx
    obtain ⟨_,⟨t,tc,rfl⟩,lo,hi⟩ := h _ ha
    exact ⟨_,order_code.mpr hi,(set_decode _ _).mpr tc,order_code.mpr lo⟩

def ClosedCode (M D X : ZFSet.{u}) :=
  X ⊆ through D ∧ (∀ p ∈ through D, Approaches X p → p ∈ X) ∧
    ∀ p ∈ X, ¬ Approaches X p → Cof M p Ω

theorem ground_code :
    GroundClosed M C ↔ closedSet C ∈ M ∧ ClosedCode M (ord δ) (closedSet C) := by
  constructor
  · rintro ⟨m,h,k⟩
    refine ⟨m,closed_inside _,?_,?_⟩
    · intro p hp
      obtain ⟨i,rfl⟩ := through_iff.mp hp
      exact fun h' => (set_decode _ _).mpr
        (isClosed_iff_accPt.mp h i ((meets_iff _).mp h'))
    · intro p hp iso
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hp
      exact k ⟨i.val,i.property,mt (meets_iff _).mpr iso⟩
  · rintro ⟨m,_,h,k⟩
    refine ⟨m,isClosed_iff_accPt.mpr ?_,?_⟩
    · intro i hi
      exact (set_decode C i).mp (h _ (through_iff.mpr ⟨i,rfl⟩) ((meets_iff _).mpr hi))
    · intro p
      exact k _ ((set_decode _ _).mpr p.property.1) (mt (meets_iff _).mp p.property.2)

theorem raw_ground (hyp : Hyp M (ord δ) L) {J₀ : ZFSet.{u}}
    (d : Data M (ord δ) L V T E J₀ X Y) (c : ZFSet.{u}) :
    (∃ S : Input M (ord δ), closedSet (accumulation (decode S)) = c) ↔
      c ∈ M ∧ ClosedCode M (ord δ) c := by
  constructor
  · rintro ⟨S,rfl⟩
    exact ground_code.mp ((ground_characterization hyp d _).mp ⟨S,rfl⟩)
  · intro h
    have eq := encode_points h.2.1
    obtain ⟨S,k⟩ := (ground_characterization hyp d (Points δ c)).mpr (ground_code.mpr (eq.symm ▸ h))
    exact ⟨S,(congrArg closedSet k).trans eq⟩

section
variable {A : Type (u+1)} {c : Env M A} {d e : A → ZFSet.{u}}

def approachTest (W : Space M) (hx : Slot c d) (hp : Slot c e) :
    Test c (fun z => Approaches (d z) (e z)) :=
  (Test.Nonvoid W hp).and (Test.every W hp (Test.someIn W hp.up
    ((Test.mem Slot.new hx.up.up).and (Test.mem Slot.new.up Slot.new))))
end

theorem closed_collection (W : Space M) (hd : D ∈ M) (hw : Ω ∈ M) :
    ∃ Y ∈ M, ∀ z, z ∈ Y ↔ z ∈ M ∧ ClosedCode M D z := by
  have hm := through_mem W hd
  obtain ⟨P,pm,pow⟩ := W.power hm
  have v := two hm hw
  obtain ⟨Y,ym,h⟩ := select W pm v ((Test.every W (parameter v 0)
    ((approachTest W input.up Slot.new).imp (Test.mem Slot.new input.up))).and
    (Test.every W input ((approachTest W input.up Slot.new).not.imp
      (Test.cofinality W Slot.new (parameter v 1).up))))
  refine ⟨Y,ym,fun z => ?_⟩
  rw [h,pow]
  exact and_assoc

end ClosedSites.Shared
end
