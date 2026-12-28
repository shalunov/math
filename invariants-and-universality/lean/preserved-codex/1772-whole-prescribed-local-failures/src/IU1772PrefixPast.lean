import IU1772BookSite
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def BeforeAt (M V l i r p : ZFSet.{u}) :=
  split M p fun _ f => (∀ x ∈ f, x ∈ prod i l) ∧
    ∀ j ∈ i, ∀ Y ∈ V, pair j Y ∈ r → p ∈ Y

def current (M D V l i r : ZFSet.{u}) := ZFSet.sep (BeforeAt M V l i r) D

theorem current_iff (ha : a ∈ M) (hf : f ∈ M) :
    pair a f ∈ current M D V l i r ↔ pair a f ∈ D ∧ f ⊆ prod i l ∧
      ∀ j ∈ i, ∀ Y ∈ V, pair j Y ∈ r → pair a f ∈ Y := by
  rw [current,mem_sep,BeforeAt,split_iff,and_iff_right ha,and_iff_right hf]
  rfl

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def beforeTest (hv : Slot ctx b) (hl : Slot ctx l) (hi : Slot ctx i)
    (hr : Slot ctx r) (hp : Slot ctx p) :
    Test ctx (fun v => BeforeAt M (b v) (l v) (i v) (r v) (p v)) :=
  splitTest W hp (fun v _ f => (∀ x ∈ f, x ∈ prod (i v) (l v)) ∧
    ∀ j ∈ i v, ∀ Y ∈ b v, pair j Y ∈ r v → p v ∈ Y)
    ((Test.every W Slot.new (Test.prod W hi.up.up.up hl.up.up.up Slot.new)).and
      (Test.every W hi.up.up (Test.every W hv.up.up.up
        ((Test.edge W Slot.new.up Slot.new hr.up.up.up.up).imp
          (Test.mem hp.up.up.up.up Slot.new)))))

def equalityTest (hd : Slot ctx d) (hy : Slot ctx y) (φ : α → ZFSet.{u} → Prop)
    (test : Test ctx.more (fun w => φ w.2 w.1)) :
    Test ctx (fun v => y v = ZFSet.sep (φ v) (d v)) := by
  apply ((subTest W hy hd).and (Test.every W hd
    ((Test.mem Slot.new hy.up).iff test))).iff_of
  intro v _
  dsimp only
  constructor
  · rintro ⟨s,k⟩
    exact ZFSet.ext fun z => Iff.trans
      ⟨fun h => ⟨s h,(k z (s h)).mp h⟩,fun h => (k z h.1).mpr h.2⟩ mem_sep.symm
  · intro e
    rw [e]
    exact ⟨fun _ h => (mem_sep.mp h).1,fun _ h => mem_sep.trans (and_iff_right h)⟩

def currentTest (hd : Slot ctx d) (hv : Slot ctx b) (hl : Slot ctx l)
    (hi : Slot ctx i) (hr : Slot ctx r) (hc : Slot ctx c) :
    Test ctx (fun v => c v = current M (d v) (b v) (l v) (i v) (r v)) :=
  equalityTest W hd hc (fun v => BeforeAt M (b v) (l v) (i v) (r v))
    (beforeTest W hv.up hl.up hi.up hr.up Slot.new)
end

theorem current_mem (W : Space M) (dm : D ∈ M) (vm : V ∈ M) (lm : l ∈ M)
    (im : i ∈ M) (rm : r ∈ M) : current M D V l i r ∈ M := by
  have v := ((two im rm).cons lm).cons vm
  exact sep_mem W dm v _ (beforeTest W (parameter v 0) (parameter v 1)
    (parameter v 2) (parameter v 3) input)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end
