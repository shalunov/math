import IU1772ChannelSetTrace
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Lift (W : Space M) (P Q A n t F Z : ZFSet.{u}) :=
  ∃ K ∈ M, K = traces W P Q t F ∧ ∃ Y ∈ M, Y = windows M P n t K ∧ Z = pull M (prod t t) A Y

theorem lift_iff (W : Space M) (B : GroundZF M) (P Q : InternalForcing M)
    (hn : n ∈ M) (ht : t ∈ M) (N : Code P) :
    Lift W P.carrier P.orderCode (together W P Q).carrier n t N.raw Z ↔
      Z = lifted W P Q n t (heights P B ht N) := by
  rw [Lift,actual W B P ht N]
  constructor
  · rintro ⟨K,_,rfl,Y,_,rfl,eq⟩
    exact eq
  intro eq
  have m := (heights_read P B ht N).1
  exact ⟨_,m,rfl,_,windows_mem W P.carrier_mem hn ht m,rfl,eq⟩

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W
def windowsTest (hp : Slot ctx p) (hn : Slot ctx e) (ht : Slot ctx t)
    (hk : Slot ctx k) (hy : Slot ctx y) :
    Test ctx (fun v => y v = windows M (p v) (e v) (t v) (k v)) :=
  onProd W ht ht (fun v X => y v = pairSep
    (fun a q => split M a fun x z => Window M (e v) (t v) (k v) x z q) X (p v))
    (relationTest W Slot.new hp.up hy.up
      (fun v a q => split M a fun x z => Window M (e v.2) (t v.2) (k v.2) x z q)
      (splitTest W (ctx := ctx.more.more.more) Slot.new.up (fun v x z => Window M (e v.2.2.2) (t v.2.2.2) (k v.2.2.2) x z v.1)
        (windowTest W hn.up.up.up.up.up ht.up.up.up.up.up hk.up.up.up.up.up Slot.new.up Slot.new
          Slot.new.up.up)))

def liftTest (B : GroundZF M) (hp : Slot ctx p) (hq : Slot ctx q) (ha : Slot ctx a)
    (hn : Slot ctx e) (ht : Slot ctx t) (hf : Slot ctx f) (hz : Slot ctx z) :
    Test ctx (fun v => Lift W (p v) (q v) (a v) (e v) (t v) (f v) (z v)) :=
  ((tracesTest W B hp.up hq.up ht.up hf.up Slot.new).and
    ((windowsTest W hp.up.up hn.up.up ht.up.up Slot.new.up Slot.new).and
      (onProd W ht.up.up ht.up.up (fun v X => z v.2.2 = pull M X (a v.2.2) v.1)
        (pullTest W Slot.new ha.up.up.up Slot.new.up hz.up.up.up))).ex).ex
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.ChannelSet
end
