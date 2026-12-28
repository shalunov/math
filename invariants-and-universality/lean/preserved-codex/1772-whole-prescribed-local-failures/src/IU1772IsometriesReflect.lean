import IU1772IsometriesStem
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem shorten (a : pair x u ∈ E) {j : Nat}
    (w : Relative.Walk N (Events.pool O r t Y Z) (forest N r O t k Y Z I) (num j) u v) :
    ∃ y ∈ r, Stem N r k I E y v ∧ Relative.Walk N r D (num j) x y := by
  have d := pl.host
  have W := d.space
  have o := d.digits
  induction j generalizing v with
  | zero =>
    have eq := zero_end w
    subst v
    have xr := (pair_mem_prod.mp (pl.sub a)).1
    exact ⟨_,xr,stem_here a,zero_walk W d.rm xr⟩
  | succ j ih =>
    obtain ⟨z,_,l,e⟩ := peel W (Events.pool_mem d.toStock) w
    obtain ⟨y,yr,s,t⟩ := ih l
    have k : ∃ b ∈ r, Stem N r k I E b v ∧ (y = b ∨ pair y b ∈ D) := by
      rcases e with rfl|g
      · exact ⟨_,yr,s,.inl rfl⟩
      exact advance pl s yr g
    obtain ⟨b,br,c,q⟩ := k
    exact ⟨_,br,c,follow W d.rm (o.1.sub (o.mem (j+1))) t (num_step j) br q⟩

theorem isometric :
    Isometric N r D (Events.pool O r t Y Z) (forest N r O t k Y Z I) E := by
  have d := pl.host
  have pm := Events.pool_mem d.toStock
  refine ⟨planted_embedding pl,?_⟩
  intro x _ y _ u _ v _ n _ a b f
  constructor
  · exact carry d.space d.ac d.rm pm pl.em (Planting.fn pl)
      (fun _ _ _ _ h g => (edge_iff pl h g).mp) a b
  intro w
  obtain ⟨j,rfl⟩ := finite_digit f
  obtain ⟨z,_,s,w'⟩ := shorten pl a w
  exact stem_image pl s b ▸ w'

end MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
end
