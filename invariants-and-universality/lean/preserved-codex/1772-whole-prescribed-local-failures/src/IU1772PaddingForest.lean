import IU1772PaddingDegrees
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


theorem same_size (W : Space N) (xm : X ∈ N) (ym : Y ∈ N) (zm : Z ∈ N)
    (a : EqualSize N X Y) (b : EqualSize N Y Z) : EqualSize N X Z := by
  have u := EqualSize.reverse W xm ym a
  have v := EqualSize.reverse W ym zm b
  obtain ⟨f,fm,i,_⟩ := a
  obtain ⟨g,gm,j,_⟩ := b
  exact bernstein W xm zm (compose_injections W xm ym zm ⟨_,fm,i⟩ ⟨_,gm,j⟩)
    (compose_injections W zm ym xm v u)

theorem acyclic (W : Space N) (xm : X ∈ N) (fm : f ∈ N) (inj : Injects X r f)
    (acy : Acyclic N X D) : Acyclic N r (pad X D r f) := by
  intro T tm _ nv fin
  by_cases onto : ∀ y ∈ T, ∃ x ∈ X, pair x y ∈ f
  · have pm := pull_mem W xm fm tm
    have eq := restrict_equal W xm fm tm inj onto
    obtain ⟨y,hy,_⟩ := nv
    obtain ⟨x,hx,e⟩ := onto _ hy
    have xp := pull_iff.mpr ⟨hx,y,hy,e⟩
    obtain ⟨n,nm,fn,s⟩ := fin
    obtain ⟨a,k,l⟩ := acy _ pm (fun _ h => (pull_iff.mp h).1) ⟨x,xp,rfl⟩
      ⟨_,nm,fn,same_size W pm tm nm eq s⟩
    obtain ⟨_,b,hb,u⟩ := pull_iff.mp k
    refine ⟨_,hb,?_⟩
    intro z hz w hw v t
    obtain ⟨c,hc,p,cx⟩ := down_edge inj u v
    obtain ⟨d,hd,q,dx⟩ := down_edge inj u t
    have cd := l c (pull_iff.mpr ⟨hc,z,hz,p⟩) d (pull_iff.mpr ⟨hd,w,hw,q⟩) cx dx
    exact (inj.1.2 c hc).unique p (cd.symm ▸ q)
  push Not at onto
  obtain ⟨y,hy,h⟩ := onto
  refine ⟨y,hy,?_⟩
  intro _ _ _ _ e _
  obtain ⟨_,_,x,hx,_,_,u,_⟩ := rel_pair.mp e
  exact (h x hx u).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
