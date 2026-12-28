import IU1772DiagonalsBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem omit_label (d : LimitBase N r O) (sq : Squares N r) (fx : Fixed N r)
    (hm : H ∈ N) (cr : C ∈ r) (ar : a ∈ r) :
    ∃ b ∈ r, Infinite N b ∧ a ⊆ b ∧ ∀ x ∈ a, ¬ Glimpse N r H C x b := by
  have W := d.space
  have o := d.sing.1.1.1
  obtain ⟨m,mr,am,cm⟩ := bounded_pair d ar cr
  obtain ⟨t,tr,it,mt⟩ := bigger d fx mr
  have at' := o.2.1 _ tr _ mt _ am
  have ct := o.2.1 _ tr _ mt _ cm
  have tm := W.down d.rm tr
  have ma := W.down d.rm ar
  have im := insert_mem W ma ma
  have km := bank_mem W d.rm hm (W.down d.rm cr) ma
  have sub : insert a a ⊆ t := fun _ h => (mem_insert_iff.mp h).elim
    (fun e => e.symm ▸ at') (fun k => o.2.1 _ tr _ at' _ k)
  have sz := Regions.combine W d.ac tm (sq _ tr it) im (identity_below W im sub) d.rm km
    (fun _ k => fibre d hm cr ar tr k (o.2.1 _ tr _ at') (o.2.1 _ tr _ ct))
  obtain ⟨b,br,ib,out⟩ := missing d fx (collect_mem W d.rm im km) ⟨t,tr,it.1.1,sz⟩
  have no (x) (hx : x ∈ insert a a) (k : (x = a ∧ b ∈ a) ∨ (x ∈ a ∧ Glimpse N r H C x b)) :
      False := out (collect_iff.mpr ⟨br,x,hx,rel_pair.mpr ⟨hx,br,k⟩⟩)
  refine ⟨b,br,ib,?_,fun x h k => no x (mem_insert_iff.mpr (.inr h)) (.inr ⟨h,k⟩)⟩
  rcases o.2.2 _ ar _ br with k|k|k
  · exact o.2.1 _ br _ k
  · exact k ▸ (fun _ u => u : a ⊆ a)
  exact (no a (mem_insert_iff.mpr (.inl rfl)) (.inl ⟨rfl,k⟩)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
end
