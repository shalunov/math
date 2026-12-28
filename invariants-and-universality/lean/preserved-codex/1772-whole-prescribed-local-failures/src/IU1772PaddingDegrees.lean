import IU1772PaddingRange
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem neighbors : Neighbors X D x (payload X D x) :=
  ⟨fun _ z => (payload_iff.mp z).1,fun _ h =>
    ⟨fun w => (payload_iff.mp w).2,fun k => payload_iff.mpr ⟨h,k⟩⟩⟩

theorem back_size (W : Space N) (xm : X ∈ N) (fm : f ∈ N) (tm : T ∈ N)
    (inj : Injects X r f) (xy : pair x y ∈ f) (nb : Neighbors r (pad X D r f) y T)
    (bm : b ∈ N) (n : Neighbors X D x b) : Below N T b := by
  obtain ⟨p,m,a⟩ := EqualSize.reverse W bm tm (neighbors_equal W xm fm tm inj xy nb n)
  exact ⟨p,m,a⟩

theorem degree (W : Space N) (xm : X ∈ N) (dm : D ∈ N) (rm : r ∈ N) (fm : f ∈ N)
    (inj : Injects X r f) : SameDegree N X D r (pad X D r f) f := by
  refine ⟨pad_induced inj,?_⟩
  intro x hx y hy e
  have bm := payload_mem' W xm dm (W.down xm hx)
  have tm := payload_mem' W rm (pad_mem W xm dm rm fm) (W.down rm hy)
  exact ⟨_,bm,_,tm,neighbors,neighbors,back_size W xm fm tm inj e neighbors bm neighbors⟩

theorem cap (d : LimitBase N r O) (xm : X ∈ N) (dm : D ∈ N) (fm : f ∈ N)
    (inj : Injects X r f) (c : Cap N r X D) : Cap N r r (pad X D r f) := by
  have W := d.space
  intro y hy
  have tm := payload_mem' W d.rm (pad_mem W xm dm d.rm fm) (W.down d.rm hy)
  by_cases a : ∃ x ∈ X, pair x y ∈ f
  · obtain ⟨x,hx,e⟩ := a
    obtain ⟨b,bm,s,sr,n,i⟩ := c _ hx
    exact ⟨_,tm,_,sr,neighbors,compose_injections W tm bm (W.down d.rm sr)
      (back_size W xm fm tm inj e neighbors bm n) i⟩
  refine ⟨_,tm,_,o_lt d,neighbors,identity_below W tm ?_⟩
  intro z h
  obtain ⟨_,_,x,hx,_,_,xy,_⟩ := rel_pair.mp (payload_iff.mp h).2
  exact (a ⟨x,hx,xy⟩).elim

theorem padded_low (d : LimitBase N r O) (xm : X ∈ N) (dm : D ∈ N)
    (low : LowGraph N r X D) (fm : f ∈ N) (inj : Injects X r f) :
    LowGraph N r r (pad X D r f) :=
  ⟨⟨pad_simple low.1.1 inj,identity_below d.space d.rm (fun _ h => h)⟩,cap d xm dm fm inj low.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
