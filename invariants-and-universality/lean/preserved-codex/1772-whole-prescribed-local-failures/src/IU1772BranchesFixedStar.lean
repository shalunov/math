import IU1772BranchesFixedFan
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


structure Star (N r O C H F X R : ZFSet.{u}) : Prop extends Palette N r O C H F where
  xm : X ∈ N
  rm' : R ∈ N
  sub : Below N X r
  layout : Layout X C R
  sizes : ∀ c ∈ C, ∀ b ∈ r, pair c b ∈ F → EqualSize N (payload X R c) b

variable (d : Star N r O C H F X R)
include d

theorem star_mem : fan X C R ∈ N :=
  fan_mem d.space d.xm (d.space.down d.rm d.cr) d.rm'

theorem leaf_size (hx : x ∈ X) (a : ¬ Tip C x) :
    Below N (payload X (fan X C R) x) C := by
  have W := d.space
  have cm := W.down d.rm d.cr
  have pm := payload_mem' W d.xm (star_mem d) (W.down d.xm hx)
  have v := two cm cm
  refine ⟨_,relation W pm cm v (fun y c => y = pair C c)
    (Test.pairIs W (parameter v 0).up.up Slot.new Slot.new.up),⟨rel_sub,?_⟩,?_⟩
  · intro y k
    obtain ⟨c,h,e,_⟩ := (leaf_edge d.layout a).mp (payload_iff.mp k).2
    exact ⟨_,rel_pair.mpr ⟨k,h,e⟩,fun _ u =>
      (pair_inj.mp ((rel_pair.mp u).2.2.symm.trans e)).2⟩
  exact fun _ _ _ u v => (rel_pair.mp u).2.2.trans (rel_pair.mp v).2.2.symm

theorem center_size (hc : c ∈ C) (br : b ∈ r) (cb : pair c b ∈ F) :
    EqualSize N (payload X (fan X C R) (pair C c)) b := by
  have e : payload X (fan X C R) (pair C c) = payload X R c := by
    ext z
    rw [payload_iff,payload_iff,fan_edge d.layout hc]
  exact e.symm ▸ d.sizes _ hc _ br cb

theorem star_low : LowGraph N r X (fan X C R) := by
  refine ⟨⟨fan_simple d.layout,d.sub⟩,?_⟩
  intro x hx
  have pm := payload_mem' d.space d.xm (star_mem d) (d.space.down d.xm hx)
  by_cases a : Tip C x
  · obtain ⟨c,hc,rfl⟩ := a
    obtain ⟨b,k,_⟩ := d.fn.2 _ hc
    have br := (pair_mem_prod.mp (d.fn.1 k)).2
    obtain ⟨_,m,i,_⟩ := center_size d hc br k
    exact ⟨_,pm,_,br,Padding.neighbors,_,m,i⟩
  exact ⟨_,pm,_,d.cr,Padding.neighbors,leaf_size d hx a⟩

theorem star_missed (hx : x ∈ X) (a : ¬ Tip C x) (root : ∀ c ∈ C, pair c x ∈ R) :
    ¬ ∃ f ∈ N, SameDegree N X (fan X C R) r H f :=
  unanswerable d.toPalette d.xm (star_mem d) hx (leaf_size d hx a)
    (fun _ hc _ br k => ⟨_,d.layout.tip _ hc,(leaf_edge d.layout a).mpr ⟨_,hc,rfl,root _ hc⟩,
      center_size d hc br k⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
