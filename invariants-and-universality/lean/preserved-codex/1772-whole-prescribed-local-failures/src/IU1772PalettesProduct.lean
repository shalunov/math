import IU1772PalettesInside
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


def Hard (N : ZFSet.{u}) (kind : Kind) (r : ZFSet.{u}) :=
  ∀ H ∈ N, Simple r H →
    ∃ X ∈ N, ∃ D ∈ N, Guest N kind r X D ∧ ¬∃ g ∈ N, SameDegree N X D r H g

theorem family_escape (d : LimitBase N r O) (kind : Kind)
    (k : kind = .bipartite ∨ kind = .valency ∨ kind = .forest)
    (avoid : Hard N kind r) : Miss N kind r := by
  have W := d.space
  intro I im F fm b cov
  obtain ⟨Y,py⟩ := W.power (W.prod d.rm d.rm)
  have hs := unrestricted cov
  obtain ⟨R,rm,fn,rep⟩ := replicas W d.ac d.rm im fm hs py
  have z := (show Fits N r I from ⟨im,b⟩).prod W d.rm d.square
    (show Fits N r r from ⟨d.rm,identity_below W d.rm (fun _ l => l)⟩)
  obtain ⟨p,m,u⟩ := z.2
  have sm := stack_mem W im d.rm rm py.1
  obtain ⟨X,xm,D,dm,q,no⟩ := avoid _ (pad_mem W z.1 sm d.rm m)
    (pad_simple (stack_simple (induced_rep rep)) u)
  refine ⟨_,xm,_,dm,q,?_⟩
  rintro ⟨i,hi,A,am,B,_,f,l,a,e⟩
  have sd : SameDegree N X D A B f := by
    rcases k with rfl|rfl|rfl
    · exact e
    · exact e
    exact (show Relative.Isometric N X D A B f from e).1
  obtain ⟨H,h,_⟩ := fn.2 _ hi
  obtain ⟨_,_,_,_,_,g,gm,at',b⟩ := rep _ _ h
  obtain ⟨rfl,rfl⟩ := at_unique hs a at'
  obtain ⟨v,vm,j⟩ := via W xm am d.rm l gm sd b
  obtain ⟨c,cm,t⟩ := component W d.rm im rm py.1 fn hi h
  obtain ⟨w,wm,x⟩ := via W xm d.rm z.1 vm cm j t
  exact no (via W xm z.1 d.rm wm m x (degree W z.1 sm d.rm m u))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Palettes
end
