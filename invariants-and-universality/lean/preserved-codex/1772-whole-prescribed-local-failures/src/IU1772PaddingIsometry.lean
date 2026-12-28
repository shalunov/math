import IU1772PaddingWalk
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


theorem retract (W : Space N) (ac : Indexing N) (xm : X ∈ N) (rm : r ∈ N) (fm : f ∈ N)
    (inj : Injects X r f) (hx : x ∈ X) :
    ∃ g ∈ N, IsFunc r X g ∧ ∀ v ∈ X, ∀ w ∈ r, pair v w ∈ f → pair w v ∈ g := by
  let Q (w v : ZFSet.{u}) := ∀ s ∈ X, pair s w ∈ f → s = v
  have v := two xm fm
  have m : pairSep Q r X ∈ N := relation W rm xm v _ (Test.every W (parameter v 0).up.up
    ((Test.edge W Slot.new Slot.new.up.up (parameter v 1).up.up.up).imp
      (Test.eq Slot.new Slot.new.up)))
  have all (w) (_ : w ∈ r) : ∃ v ∈ X, Q w v := by
    by_cases yes : ∃ v ∈ X, pair v w ∈ f
    · obtain ⟨z,h,e⟩ := yes
      exact ⟨z,h,fun _ _ k => inj.2 _ _ _ k e⟩
    exact ⟨x,hx,fun _ b k => (yes ⟨_,b,k⟩).elim⟩
  obtain ⟨g,gm,fn,z⟩ := internal_choice W ac rm xm m all
  refine ⟨_,gm,fn,?_⟩
  intro a ha w hw p
  obtain ⟨b,l,_⟩ := fn.2 w hw
  exact (z _ _ l a ha p).symm ▸ l

theorem isometry (d : LimitBase N r O) (xm : X ∈ N) (dm : D ∈ N) (fm : f ∈ N)
    (inj : Injects X r f) : Isometric N X D r (pad X D r f) f := by
  have W := d.space
  refine ⟨degree W xm dm d.rm fm inj,?_⟩
  intro x hx y hy a ha b hb n _ p q _
  constructor
  · refine carry W d.ac xm d.rm fm inj.1 ?_ p q
    intro s t v w l k e
    obtain ⟨sx,vr⟩ := pair_mem_prod.mp (inj.1.1 l)
    obtain ⟨tx,wr⟩ := pair_mem_prod.mp (inj.1.1 k)
    exact rel_pair.mpr ⟨vr,wr,s,sx,t,tx,l,k,e⟩
  obtain ⟨g,gm,fn,ret⟩ := retract W d.ac xm d.rm fm inj hx
  refine carry W d.ac d.rm xm gm fn ?_ (ret _ hx _ ha p) (ret _ hy _ hb q)
  intro v w s t l k e
  obtain ⟨vr,wr,i,ix,j,jx,u,z,m⟩ := rel_pair.mp e
  rw [← (fn.2 v vr).unique (ret _ ix _ vr u) l,← (fn.2 w wr).unique (ret _ jx _ wr z) k]
  exact m
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
