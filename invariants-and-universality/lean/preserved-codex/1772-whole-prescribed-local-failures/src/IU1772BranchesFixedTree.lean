import IU1772BranchesFixedSlice
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def treeRows (r C F : ZFSet.{u}) :=
  pairSep (fun c x => x = pair C C ∨ ∃ b ∈ r, pair c b ∈ F ∧ ∃ j ∈ b, x = pair c j)
    C (prod r r)

theorem root_not_tip : ¬ Tip C (pair C C) := by
  rintro ⟨c,h,e⟩
  have k : C ∈ C := (pair_inj.mp e).2.symm ▸ h
  exact mem_asymm k k

theorem tree_layout (o : OrdinalSet r) (cr : C ∈ r) : Layout (prod r r) C (treeRows r C F) := by
  constructor
  · intro c hc
    exact pair_mem_prod.mpr ⟨cr,o.1 _ cr _ hc⟩
  intro c hc x h
  obtain ⟨_,w,k⟩ := rel_pair.mp h
  refine ⟨w,?_⟩
  rcases k with rfl|⟨_,_,_,j,_,rfl⟩
  · exact root_not_tip
  rintro ⟨_,_,e⟩
  have u : C ∈ C := (pair_inj.mp e).1 ▸ hc
  exact mem_asymm u u

theorem tree_star (d : Palette N r O C H F) :
    Star N r O C H F (prod r r) (treeRows r C F) := by
  have W := d.space
  have o := d.sing.1.1.1
  have cm := W.down d.rm d.cr
  have m := W.prod d.rm d.rm
  have v := (two cm d.fm).cons d.rm
  refine ⟨d,m,?_,d.square,tree_layout o d.cr,?_⟩
  · exact relation W cm m v _ 
      (Test.or (Test.pairIs W (parameter v 1).up.up (parameter v 1).up.up Slot.new) (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up) (Test.someIn W Slot.new (Test.pairIs W Slot.new.up.up.up Slot.new Slot.new.up.up)))))
  intro c hc b br e
  have cc := o.1 _ d.cr _ hc
  have eq : payload (prod r r) (treeRows r C F) c = insert (pair C C) (slice c b) := by
    ext x
    constructor
    · intro h
      rcases (rel_pair.mp (payload_iff.mp h).2).2.2 with k|⟨t,_,q,j,jt,p⟩
      · exact mem_insert_iff.mpr (.inl k)
      exact mem_insert_iff.mpr (.inr (slice_iff.mpr ⟨_,(d.fn.2 _ hc).unique q e ▸ jt,p⟩))
    intro h
    rcases mem_insert_iff.mp h with rfl|k
    · have x := pair_mem_prod.mpr (And.intro d.cr d.cr)
      exact payload_iff.mpr ⟨x,rel_pair.mpr ⟨hc,x,.inl rfl⟩⟩
    obtain ⟨j,jb,rfl⟩ := slice_iff.mp k
    have x := pair_mem_prod.mpr (And.intro cc (o.1 _ br _ jb))
    exact payload_iff.mpr ⟨x,rel_pair.mpr ⟨hc,x,.inr ⟨_,br,e,_,jb,rfl⟩⟩⟩
  rw [eq]
  exact enlarged d.toLimitBase (W.down cm hc) (W.down d.rm br) (d.inf _ _ e) (W.pairing cm cm)
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
