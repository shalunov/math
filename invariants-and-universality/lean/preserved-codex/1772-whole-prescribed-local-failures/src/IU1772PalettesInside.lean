import IU1772PalettesSelect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Palettes
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem component (W : Space N) (rm : r ∈ N) (im : I ∈ N) (Rm : R ∈ N) (ym : Y ∈ N)
    (fn : IsFunc I Y R) (hi : i ∈ I) (h : pair i H ∈ R) :
    ∃ f ∈ N, SameDegree N r H (prod I r) (stack I r R Y) f := by
  let v := two (W.down im hi) rm
  have m := relation W rm (W.prod im rm) v (fun x a => a = pair i x)
    (Test.pairIs W (parameter v 0).up.up Slot.new.up Slot.new)
  have hy := (pair_mem_prod.mp (fn.1 h)).2
  refine ⟨_,m,⟨⟨⟨rel_sub,?_⟩,?_⟩,?_⟩,?_⟩
  · intro x hx
    exact ⟨_,rel_pair.mpr ⟨hx,pair_mem_prod.mpr ⟨hi,hx⟩,rfl⟩,fun _ l => (rel_pair.mp l).2.2⟩
  · intro x y a k l
    exact (pair_inj.mp ((rel_pair.mp k).2.2.symm.trans (rel_pair.mp l).2.2)).2
  · intro x hx y hy' a _ b _ k l
    rw [(rel_pair.mp k).2.2,(rel_pair.mp l).2.2,stack_pair]
    refine ⟨fun e => ⟨⟨hi,hx⟩,⟨hi,hy'⟩,rfl,H,hy,h,e⟩,?_⟩
    rintro ⟨_,_,_,_,_,u,w⟩
    exact single_value fn u h ▸ w
  intro x hx y _ q
  rw [(rel_pair.mp q).2.2]
  have bm := payload_mem' W rm (W.down ym hy) (W.down rm hx)
  have cm := payload_mem' W (W.prod im rm) (stack_mem W im rm Rm ym)
    (W.pairing (W.down im hi) (W.down rm hx))
  refine ⟨_,bm,_,cm,neighbors,neighbors,_,relation W cm bm v
    (fun a z => a = pair i z) (Test.pairIs W (parameter v 0).up.up Slot.new Slot.new.up),
    ⟨rel_sub,?_⟩,?_⟩
  · intro w wh
    obtain ⟨u,e⟩ := payload_iff.mp wh
    obtain ⟨j,_,z,hz,rfl⟩ := mem_prod.mp u
    obtain ⟨_,_,rfl,_,_,u,t⟩ := stack_pair.mp e
    have b := payload_iff.mpr ⟨hz,show pair x z ∈ H from single_value fn u h ▸ t⟩
    exact ⟨_,rel_pair.mpr ⟨wh,b,rfl⟩,fun _ l => (pair_inj.mp (rel_pair.mp l).2.2.symm).2⟩
  exact fun _ _ _ a b => (rel_pair.mp a).2.2.trans (rel_pair.mp b).2.2.symm
end MixedBV.Ground.Relative.Native.Signed.Fusion.Palettes
end
