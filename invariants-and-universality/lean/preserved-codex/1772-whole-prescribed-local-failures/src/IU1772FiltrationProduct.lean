import IU1772FiltrationEmbed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


structure Placed (N r O k D A F U G : ZFSet.{u}) : Prop extends Flow N r O k D A F where
  gm : G ∈ N
  has : ∀ b ∈ bands N r k, ∃ j f, pair b (pair j f) ∈ G
  unique : ∀ b z w, pair b z ∈ G → pair b w ∈ G → z = w
  reads : ∀ b j f, pair b (pair j f) ∈ G → j ∈ b ∧ ImageAt N r O D A U b f ∧
    ∃ a ∈ r, Band N r k a b ∧ ∀ x ∈ r, x ∈ tier N r O A a → ∀ i ∈ b, pair x i ∈ f → i ∈ j

theorem place (d : Atlas N r O t k Δ T U I) (dm : D ∈ N) (low : LowGraph N r r D) :
    ∃ A F G, Placed N r O k D A F U G := by
  have W := d.space
  obtain ⟨A,F,q⟩ := make_flow d dm low
  obtain ⟨Y,p⟩ := W.power (W.prod d.rm d.rm)
  obtain ⟨G,m,g,v⟩ := internal_choice W d.ac (bands_mem d.toCut) (W.prod d.rm p.1)
    (picture_mem d q p.1) (fun _ w => embed_stage d q p w)
  refine ⟨_,_,_,q,m,?_,fun _ _ _ => single_value g,fun _ _ _ l => field_pair.mp (v _ _ l)⟩
  intro b bb
  obtain ⟨z,h,_⟩ := g.2 _ bb
  obtain ⟨j,_,f,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (g.1 h)).2
  exact ⟨j,f,h⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
