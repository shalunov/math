import IU1772AnchorTraces
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Section (M X R Y Z k a p n t : ZFSet.{u}) :=
  ∃ u ∈ M, u = fiber R Y k ∧
  ∃ h ∈ M, h = fiber X Z u ∧
    split M p fun b _ => split M a fun x z => Window M n t h x z b

def channel (M X R Y Z U A n t : ZFSet.{u}) :=
  pairSep (fun k w => split M w fun a p => Section M X R Y Z k a p n t) A (prod (prod t t) U)

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def fiberTest (hx : Slot ctx x) (hr : Slot ctx r) (hk : Slot ctx k) (hy : Slot ctx y) :
    Test ctx (fun v => y v = fiber (x v) (r v) (k v)) :=
  equalityTest W hx hy (fun v a => pair (k v) a ∈ r v)
    (Test.edge W hk.up Slot.new hr.up)

def sectionTest (hx : Slot ctx x) (hr : Slot ctx r) (hy : Slot ctx y) (hz : Slot ctx z)
    (hk : Slot ctx k) (ha : Slot ctx a) (hp : Slot ctx p) (hn : Slot ctx b) (ht : Slot ctx t) :
    Test ctx (fun v => Section M (x v) (r v) (y v) (z v) (k v) (a v) (p v) (b v) (t v)) :=
  ((fiberTest W hr.up hy.up hk.up Slot.new).and
    ((fiberTest W hx.up.up hz.up.up Slot.new.up Slot.new).and
      (splitTest W hp.up.up
        (fun v p _ => split M (a v.2.2) fun x z => Window M (b v.2.2) (t v.2.2) v.1 x z p)
        (splitTest W ha.up.up.up.up
          (fun v x z => Window M (b v.2.2.2.2) (t v.2.2.2.2) v.2.2.1 x z v.2.1)
          (windowTest W hn.up.up.up.up.up.up ht.up.up.up.up.up.up Slot.new.up.up.up.up
            Slot.new.up Slot.new Slot.new.up.up.up)))).ex).ex
end

theorem channel_mem (W : Space M) (xm : X ∈ M) (rm : R ∈ M) (ym : Y ∈ M) (zm : Z ∈ M)
    (um : U ∈ M) (am : A ∈ M) (hn : n ∈ M) (ht : t ∈ M) :
    channel M X R Y Z U A n t ∈ M := by
  have v := ((((two hn ht).cons zm).cons ym).cons rm).cons xm
  exact relation W am (W.prod (W.prod ht ht) um) v _
    (splitTest W Slot.new (fun w a p => Section M X R Y Z w.2.1 a p n t)
      (sectionTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 3).up.up.up.up Slot.new.up.up.up
        Slot.new.up Slot.new (parameter v 4).up.up.up.up (parameter v 5).up.up.up.up))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Anchor
end
