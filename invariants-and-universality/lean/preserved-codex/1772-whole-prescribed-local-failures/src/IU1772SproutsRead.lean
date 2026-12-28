import IU1772SproutsTables
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable {α : Type (u+1)} {ctx : Env N α} {r' t' O' A' P' E' U' D' : α → ZFSet.{u}}
variable {i' j' x' y' f' s' m' b' g' : α → ZFSet.{u}}
variable {t₁ t₂ s₀ : α → ZFSet.{u}}

def relTest (W : Space N) (a : Slot ctx t₁) (b : Slot ctx t₂) (s : Slot ctx s₀)
    (φ : α → ZFSet.{u} → ZFSet.{u} → Prop)
    (h : Test ctx.more.more.more (fun v => φ v.2.2.2 v.2.1 v.1)) :
    Test ctx (fun v => s₀ v = pairSep (φ v) (t₁ v) (t₂ v)) := by
  apply (Test.all (Test.iff (Test.mem Slot.new s.up) (Test.someIn W a.up (Test.someIn W b.up.up (Test.and (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up) h))))).iff_of
  intro v k
  constructor
  · intro f
    ext z
    rw [mem_pairSep]
    constructor
    · exact fun l => (f z (W.down (s.2 _ k).2 l)).mp l
    rintro ⟨x,j,y,t,rfl,hxy⟩
    exact (f _ (W.pairing (W.down (a.2 _ k).2 j) (W.down (b.2 _ k).2 t))).mpr ⟨x,j,y,t,rfl,hxy⟩
  intro e z _
  rw [show s₀ v = _ from e,mem_pairSep]

def patchTest (W : Space N) (O : Slot ctx O') (r : Slot ctx r') (E : Slot ctx E')
    (x : Slot ctx x') (s : Slot ctx s') :
    Test ctx (fun v => s' v = patch N (O' v) (r' v) (E' v) (x' v)) := by
  apply (Test.all (Test.iff (Test.mem Slot.new s.up) (Test.and (Test.mem Slot.new r.up) (meetsTest W O.up r.up E.up x.up Slot.new)))).iff_of
  intro v k
  constructor
  · intro f
    ext z
    rw [patch_iff]
    exact ⟨fun l => (f _ (W.down (s.2 _ k).2 l)).mp l,
      fun l => (f _ (W.down (r.2 _ k).2 l.1)).mpr l⟩
  intro e z _
  rw [show s' v = _ from e,patch_iff]

def linksTest (W : Space N) (r : Slot ctx r') (t : Slot ctx t') (P : Slot ctx P')
    (f : Slot ctx f') (s : Slot ctx s') :
    Test ctx (fun v => s' v = links (r' v) (t' v) (P' v) (f' v)) :=
  relTest W t t s (fun v => LocalEdge (r' v) (P' v) (f' v))
    (localTest W r.up.up.up P.up.up.up f.up.up.up Slot.new.up Slot.new)

def labelsTest (W : Space N) (r : Slot ctx r') (t : Slot ctx t') (A : Slot ctx A')
    (f : Slot ctx f') (s : Slot ctx s') :
    Test ctx (fun v => s' v = labels N (r' v) (t' v) (A' v) (f' v)) :=
  relTest W t r s (fun v => Label N (r' v) (t' v) (A' v) (f' v))
    (labelTest W r.up.up.up t.up.up.up A.up.up.up f.up.up.up Slot.new.up Slot.new)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
