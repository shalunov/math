import IU1772SiteCodeGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Act (M D t X i C O R K H Y : ZFSet.{u}) :=
  ∃ U ∈ M, U = wire M X C R i ∧
  ∃ F ∈ M, F = pairSep (fun a p => split M a fun x y => RawBit K x y p) X C ∧
  ∃ Z ∈ M, Z = pull M X C H ∧ Y = gate M D C O U F Z t i

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t u v w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def actions (hd : Slot ctx d) (ht : Slot ctx t) (hi : Slot ctx i) (hc : Slot ctx c)
    (ho : Slot ctx o) (hr : Slot ctx r) (hk : Slot ctx k) (hh : Slot ctx h) (hy : Slot ctx y) :
    Test ctx (fun v => Action M (d v) (t v) (i v) (c v) (o v) (r v) (k v) (h v) (y v)) := by
  refine onProd W ht ht (fun v X => Act M (d v) (t v) X (i v) (c v) (o v) (r v) (k v) (h v) (y v)) ?_
  exact ((wireTest W Slot.new.up hc.up.up hr.up.up hi.up.up Slot.new).and
    ((requestedTest W Slot.new.up.up hc.up.up.up hk.up.up.up Slot.new).and
      ((pullTest W Slot.new.up.up.up hc.up.up.up.up hh.up.up.up.up Slot.new).and
        (gates W hd.up.up.up.up hc.up.up.up.up ho.up.up.up.up Slot.new.up.up Slot.new.up
          Slot.new ht.up.up.up.up hi.up.up.up.up hy.up.up.up.up)).ex).ex).ex

def nowTest (hd : Slot ctx d) (hv : Slot ctx v) (ht : Slot ctx t)
    (hi : Slot ctx i) (hf : Slot ctx f) (hc : Slot ctx c) :
    Test ctx (fun w => c w = current M (d w) (v w) (letters (t w)) (i w) (f w)) :=
  onLetters W ht (fun w l => c w = current M (d w) (v w) l (i w) (f w))
    (currentTest W hd.up hv.up Slot.new hi.up hf.up hc.up)

def steps (hd : Slot ctx d) (hv : Slot ctx v) (ht : Slot ctx t)
    (ho : Slot ctx o) (hr : Slot ctx r) (hb : Slot ctx b) (hh : Slot ctx h)
    (hi : Slot ctx i) (hf : Slot ctx f) (hy : Slot ctx y) :
    Test ctx (fun w => Prefix.Step M (d w) (v w) (t w) (o w) (r w) (b w) (h w) (i w) (f w) (y w)) :=
  ((nowTest W hd.up hv.up ht.up hi.up hf.up Slot.new).and
    ((orderTest W ho.up.up Slot.new.up Slot.new).and
      ((Test.edge W hi.up.up.up Slot.new hb.up.up.up).and
        (actions W hd.up.up.up ht.up.up.up hi.up.up.up Slot.new.up.up Slot.new.up
          hr.up.up.up Slot.new hh.up.up.up hy.up.up.up)).ex).ex).ex

def governed (he : Slot ctx e) (hd : Slot ctx d) (hv : Slot ctx v) (ht : Slot ctx t)
    (ho : Slot ctx o) (hr : Slot ctx r) (hb : Slot ctx b) (hh : Slot ctx h) (hg : Slot ctx g) :
    Test ctx (fun w => Governed (e w) (v w) (g w)
      (Prefix.Step M (d w) (v w) (t w) (o w) (r w) (b w) (h w))) := by
  apply ((Test.func W he hv hg).and (Test.every W he (Test.every W hv.up
    ((Test.edge W Slot.new.up Slot.new hg.up.up).imp
      (onPart W Slot.new.up hv.up.up hg.up.up (fun w l => Prefix.Step M (d w.2.2) (v w.2.2)
        (t w.2.2) (o w.2.2) (r w.2.2) (b w.2.2) (h w.2.2) w.2.1 l w.1)
        (steps W hd.up.up.up hv.up.up.up ht.up.up.up ho.up.up.up hr.up.up.up hb.up.up.up
          hh.up.up.up Slot.new.up.up Slot.new Slot.new.up)))))).iff_of
  intro w _
  exact ⟨fun ⟨p,k⟩ => ⟨p,fun _ q _ m => k _ q _ (pair_mem_prod.mp (p.1 m)).2 m⟩,
    fun ⟨p,k⟩ => ⟨p,fun _ q _ _ m => k _ q _ m⟩⟩
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.SiteCode
end
