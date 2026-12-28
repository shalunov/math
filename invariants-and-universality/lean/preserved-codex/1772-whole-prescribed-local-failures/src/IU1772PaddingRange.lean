import IU1772TicketsProduct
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


def Pull (X f T : ZFSet.{u}) := ZFSet.sep (fun x => ∃ y ∈ T, pair x y ∈ f) X

theorem pull_mem (W : Space N) (xm : X ∈ N) (fm : f ∈ N) (tm : T ∈ N) : Pull X f T ∈ N := by
  have v := two fm tm
  exact sep_mem W xm v _ (Test.someIn W (parameter v 1)
    (Test.edge W input.up Slot.new (parameter v 0).up))

theorem pull_iff : x ∈ Pull X f T ↔ x ∈ X ∧ ∃ y ∈ T, pair x y ∈ f := mem_sep

theorem restrict_equal (W : Space N) (xm : X ∈ N) (fm : f ∈ N) (tm : T ∈ N)
    (inj : Injects X r f) (onto : ∀ y ∈ T, ∃ x ∈ X, pair x y ∈ f) :
    EqualSize N (Pull X f T) T := by
  let v := two fm tm
  have m := pull_mem W xm fm tm
  refine ⟨_,relation W m tm v (fun x y => pair x y ∈ f)
    (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up),⟨⟨rel_sub,?_⟩,?_⟩,?_⟩
  · intro x h
    obtain ⟨hx,y,k,e⟩ := pull_iff.mp h
    exact ⟨_,rel_pair.mpr ⟨h,k,e⟩,fun _ z => (inj.1.2 _ hx).unique (rel_pair.mp z).2.2 e⟩
  · exact fun _ _ _ a b => inj.2 _ _ _ (rel_pair.mp a).2.2 (rel_pair.mp b).2.2
  intro y h
  obtain ⟨x,hx,e⟩ := onto y h
  have a := pull_iff.mpr ⟨hx,y,h,e⟩
  exact ⟨_,a,rel_pair.mpr ⟨a,h,e⟩⟩

theorem down_edge (inj : Injects X r f) (xy : pair x y ∈ f) (e : pair y w ∈ pad X D r f) :
    ∃ z ∈ X, pair z w ∈ f ∧ pair x z ∈ D := by
  obtain ⟨_,_,v,_,z,k,p,q,t⟩ := rel_pair.mp e
  exact ⟨_,k,q,inj.2 _ _ _ p xy ▸ t⟩

theorem neighbors_equal (W : Space N) (xm : X ∈ N) (fm : f ∈ N) (tm : T ∈ N)
    (inj : Injects X r f) (xy : pair x y ∈ f) (nb : Neighbors r (pad X D r f) y T)
    (n : Neighbors X D x b) : EqualSize N b T := by
  obtain ⟨hx,hy⟩ := pair_mem_prod.mp (inj.1.1 xy)
  have e : b = Pull X f T := by
    ext z
    constructor
    · intro h
      have hz := n.1 _ h
      obtain ⟨w,p,_⟩ := inj.1.2 z hz
      have hw := (pair_mem_prod.mp (inj.1.1 p)).2
      exact pull_iff.mpr ⟨hz,_,(nb.2 w hw).mpr
        (rel_pair.mpr ⟨hy,hw,x,hx,z,hz,xy,p,(n.2 _ hz).mp h⟩),p⟩
    intro h
    obtain ⟨hz,w,hw,p⟩ := pull_iff.mp h
    obtain ⟨v,_,q,t⟩ := down_edge inj xy ((nb.2 _ (nb.1 w hw)).mp hw)
    exact (n.2 _ hz).mpr (inj.2 _ _ _ q p ▸ t)
  rw [e]
  refine restrict_equal W xm fm tm inj ?_
  intro w h
  obtain ⟨z,hz,p,_⟩ := down_edge inj xy ((nb.2 _ (nb.1 _ h)).mp h)
  exact ⟨z,hz,p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
