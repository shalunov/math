import IU1772PatchesNumber
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem is_light (d : PaletteBound.Cut N r O t k) (n : NumbersAt N r D A)
    (br : b ∈ r) (p : pair x (pair b g) ∈ A) (gm : g ∈ N) (dm : D ∈ N) (xr : x ∈ r) :
    Light N r D t x ↔ t ∉ b := by
  obtain ⟨ib,v,w⟩ := n.value _ _ _ p
  have W := d.space
  have bm := W.down d.rm br
  constructor
  · rintro ⟨B,m,l,i⟩ u
    rw [← neighborhood_eq l] at v
    exact ib.2 _ u (compose_injections W bm m (tm d) v i)
  intro no
  have bt : b ⊆ t := by
    rcases d.sing.1.1.1.2.2 _ br _ d.tr with z|z|z
    · exact d.inf.1.1.1 _ z
    · exact z ▸ (fun _ k => k : b ⊆ b)
    exact (no z).elim
  have pm := payload_mem' W d.rm dm (W.down d.rm xr)
  exact ⟨_,pm,Padding.neighbors,compose_injections W pm bm (tm d) ⟨_,gm,w⟩
    (identity_below W bm bt)⟩

theorem high_label (d : PaletteBound.Cut N r O t k) (n : NumbersAt N r D A)
    (br : b ∈ r) (p : pair x (pair b g) ∈ A) (tb : t ∈ b) : b ∈ cards N r ∧ k ⊆ b := by
  have ib := (n.value _ _ _ p).1
  have inf : Infinite N b := ⟨ib,fun l => d.inf.2 ⟨d.inf.1.1,l.2.2 _ tb,
    fun _ w => l.2.2 _ (ib.1.1 _ tb _ w)⟩⟩
  exact ⟨card_iff.mpr ⟨br,inf⟩,next_below ib d.jump tb⟩

theorem count_entry (W : Space N) (n : NumbersAt N r D A)
    (p : pair x (pair b g) ∈ A) : g ∈ N := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  exact (field_mem tr (field_mem tr (W.down n.am p)).2).2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
