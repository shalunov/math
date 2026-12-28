import IU1772AdmissibleHeight
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {α : Type (u+1)} {ctx : Env M α} {a b c : α → ZFSet.{u}}
variable (W : Space M)
include W

def cross (ha : Slot ctx a) (hb : Slot ctx b) (hc : Slot ctx c) :
    Test ctx (fun w => c w = prod (a w) (b w)) := by
  apply ((Test.mem Slot.new hc.up).iff (Test.prod W ha.up hb.up Slot.new)).all.iff_of
  intro w hw
  have cp := W.prod (ha.inside hw) (hb.inside hw)
  exact ⟨fun k => ZFSet.ext fun _ =>
    ⟨fun y => (k _ (W.down (hc.inside hw) y)).mp y,fun y => (k _ (W.down cp y)).mpr y⟩,
    fun e _ _ => by rw [e]⟩

def powIs (ha : Slot ctx a) (hb : Slot ctx b) :
    Test ctx (fun w => Pow M (a w) (b w)) := by
  apply ((Test.mem Slot.new hb.up).iff (Test.Sub W Slot.new ha.up)).all.iff_of
  intro w hw
  exact ⟨fun k => ⟨hb.inside hw,fun _ =>
    ⟨fun y => ⟨W.down (hb.inside hw) y,(k _ (W.down (hb.inside hw) y)).mp y⟩,
     fun ⟨m,v⟩ => (k _ m).mpr v⟩⟩,fun q _ m =>
      ⟨fun y => ((q.2 _).mp y).2,fun y => (q.2 _).mpr ⟨m,y⟩⟩⟩

omit W in
def assign {p : α → ZFSet.{u} → Prop} (ma : ∀ w, ctx.fit w → a w ∈ M)
    (e : Test ctx.more (fun v => v.1 = a v.2)) (r : Test ctx.more (fun v => p v.2 v.1)) :
    Test ctx (fun w => p w (a w)) :=
  (e.and r).ex.iff_of fun w hw =>
    ⟨fun ⟨_,_,eq,q⟩ => eq ▸ q,fun q => ⟨_,ma w hw,rfl,q⟩⟩

def onProd (ha : Slot ctx a) (hb : Slot ctx b) (p : α → ZFSet.{u} → Prop)
    (r : Test ctx.more (fun v => p v.2 v.1)) :
    Test ctx (fun w => p w (prod (a w) (b w))) :=
  assign (fun _ h => W.prod (ha.inside h) (hb.inside h))
    (cross W ha.up hb.up Slot.new) (p := p) r
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
