import IU1772TrimmingBuild
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

omit d in
theorem copy_stack (m : copy b x s i ∈ P) :
    copy b x s i ∈ Badges.stack P a ↔ b ⊆ a := by
  exact stack_iff.trans (and_iff_right m)

theorem pm : P ∈ N := by exact (pcnt d).xm

theorem neighbor_mem (v : u ∈ P) : payload P E u ∈ N :=
  payload_mem' d.space (pm d) (em d) (d.space.down (pm d) v)

theorem gate (up : copy b x s i ∈ P) (vp : copy a y q j ∈ P)
    (v₁ : Info N x b v) (v₂ : Info N y a w) (e : pair (copy b x s i) (copy a y q j) ∈ E) :
    pair x y ∈ H ∧ Allowed N r k Δ T J b v s i a w y q j ∧
      Allowed N r k Δ T J a w q j b v x s i := by
  obtain ⟨g,_,_,_,_,h,k,l,n⟩ := (neighbors_iff d up vp).mp e
  exact ⟨g,by rw [← (info_unique h v₁).2,← (info_unique k v₂).2]; exact ⟨l,n⟩⟩

theorem upper (up : copy b x s i ∈ P) (v₁ : Info N x b v)
    (ar : a ∈ r) (ia : Infinite N a) (ba : b ⊆ a) (va : v ⊆ a) :
    Below N (payload P E (copy b x s i)) a := by
  have W := d.space
  have am := W.down d.rm ar
  have data := metadata d up
  obtain ⟨_,w⟩ := (bands_iff d.sing.1.1.1).mp data.1
  have tb := w.2.2.2.2.1.1.1 _ w.2.2.2.1 _ (w.2.2.1 _ d.jump.1)
  refine restrict_below W (neighbor_mem d up) (Badges.stack_mem W (pm d) am) am ?_
    (count_stack d.toAtlas (pcnt d) am (ia.1.1.1 _ (ba tb)) (d.sq _ ar ia))
  intro z l
  obtain ⟨zp,g⟩ := payload_iff.mp l
  obtain ⟨c,y,q,j,rfl⟩ := unpack_copy d zp
  obtain ⟨bb,_,_,_,⟨h,_,u⟩,_⟩ := metadata d zp
  have e := (gate d up zp v₁ u g).1
  refine (copy_stack zp).mpr ?_
  have o := d.sing.1.1.1
  rcases o.2.2 _ w.1 _ (mem_sep.mp bb).1 with m|m|m
  · exact fun _ h => va (d.cv.charge _ _ _ _ _ _ v₁ u e m h)
  · subst c
    exact ba
  exact fun _ h => ba (o.2.1 _ w.1 _ m _ h)

theorem host : LowGraph N r P E := by
  refine ⟨⟨trim_simple d,Badges.count_all d.toAtlas (pcnt d)⟩,?_⟩
  intro u h
  obtain ⟨b,x,s,i,rfl⟩ := unpack_copy d h
  obtain ⟨bb,_,_,_,⟨v,vr,u⟩,_⟩ := metadata d h
  obtain ⟨a,ar,ba,va⟩ := bounded_pair d.toLimitBase (mem_sep.mp bb).1 vr
  obtain ⟨z,zr,iz,az⟩ := greater d.toLimitBase d.successors ar
  exact ⟨_,neighbor_mem d h,_,zr,Padding.neighbors,upper d h u zr iz
    (iz.1.1.1 _ (iz.1.1.1 _ az _ ba)) (iz.1.1.1 _ (iz.1.1.1 _ az _ va))⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
