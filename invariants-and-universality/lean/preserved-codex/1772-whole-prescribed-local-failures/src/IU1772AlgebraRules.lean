import IU1772CollectProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Key (r j k : ZFSet.{u}) := pair r (pair j k)

def Expand (n U R F K Z i x : ZFSet.{u}) :=
  pair x i ∈ F ∨ ∃ r ∈ R, ∃ j ∈ n, ∃ k ∈ n, pair (Key r j k) i ∈ K ∧
    ∃ y ∈ U, ∃ z ∈ U, pair j y ∈ Z ∧ pair k z ∈ Z ∧ pair (pair y z) x ∈ r

def Progress (n U R F K Z : ZFSet.{u}) :=
  ∀ i ∈ n, ∀ x ∈ U, Expand n U R F K Z i x → pair i x ∈ Z

section
variable {α : Type (u+1)} {ctx : Env N α} {n a b c d e f g i j k : α → ZFSet.{u}}
variable (W : Space N)
include W

def keyTest (hr : Slot ctx a) (hj : Slot ctx j) (hk : Slot ctx k)
    (hi : Slot ctx i) (hc : Slot ctx c) :
    Test ctx (fun v => pair (Key (a v) (j v) (k v)) (i v) ∈ c v) := by
  apply ((Test.pairIs W hj.up hk.up Slot.new).and
    (doubleEdge W hr.up Slot.new hi.up hc.up)).ex.iff_of
  intro v h
  exact ⟨fun ⟨w,_,e,l⟩ => by dsimp only at e l; subst w; exact l,
    fun l => ⟨_,W.pairing (hj.inside h) (hk.inside h),rfl,l⟩⟩

def expandTest (hn : Slot ctx n) (hu : Slot ctx a) (hr : Slot ctx b) (hf : Slot ctx c)
    (hk : Slot ctx d) (hz : Slot ctx e) (hi : Slot ctx f) (hx : Slot ctx g) :
    Test ctx (fun v => Expand (n v) (a v) (b v) (c v) (d v) (e v) (f v) (g v)) :=
  (Test.edge W hx hi hf).or (Test.someIn W hr (Test.someIn W hn.up (Test.someIn W hn.up.up
    ((keyTest W Slot.new.up.up Slot.new.up Slot.new hi.up.up.up hk.up.up.up).and
      (Test.someIn W hu.up.up.up (Test.someIn W hu.up.up.up.up
        ((Test.edge W Slot.new.up.up.up Slot.new.up hz.up.up.up.up.up).and
          ((Test.edge W Slot.new.up.up Slot.new hz.up.up.up.up.up).and
            (doubleEdge W Slot.new.up Slot.new hx.up.up.up.up.up Slot.new.up.up.up.up)))))))))

def progressTest (hn : Slot ctx n) (hu : Slot ctx a) (hr : Slot ctx b) (hf : Slot ctx c)
    (hk : Slot ctx d) (hz : Slot ctx e) :
    Test ctx (fun v => Progress (n v) (a v) (b v) (c v) (d v) (e v)) :=
  Test.every W hn (Test.every W hu.up ((expandTest W hn.up.up hu.up.up hr.up.up hf.up.up
    hk.up.up hz.up.up Slot.new.up Slot.new).imp (Test.edge W Slot.new.up Slot.new hz.up.up)))
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Algebra
end
