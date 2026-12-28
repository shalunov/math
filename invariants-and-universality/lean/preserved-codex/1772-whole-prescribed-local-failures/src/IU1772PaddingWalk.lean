import IU1772PaddingForest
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


theorem carry (W : Space N) (ac : Indexing N) (xm : X ∈ N) (ym : Y ∈ N)
    (fm : f ∈ N) (fn : IsFunc X Y f)
    (hom : ∀ s t v w, pair s v ∈ f → pair t w ∈ f → pair s t ∈ D → pair v w ∈ H)
    (xa : pair x a ∈ f) (yb : pair y b ∈ f) (walk : Relative.Walk N X D n x y) :
    Relative.Walk N Y H n a b := by
  obtain ⟨j,jm,g,gm,step,gf,⟨o,oj,empty,gx⟩,gy,adj⟩ := walk
  let Q (i z : ZFSet.{u}) := ∃ t ∈ X, pair i t ∈ g ∧ pair t z ∈ f
  let v := (two gm fm).cons xm
  have m : pairSep Q j Y ∈ N := relation W jm ym v _ (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  have all (i) (k : i ∈ j) : ∃ z ∈ Y, Q i z := by
    obtain ⟨t,h,_⟩ := gf.2 _ k
    have tx := (pair_mem_prod.mp (gf.1 h)).2
    obtain ⟨z,l,_⟩ := fn.2 _ tx
    exact ⟨_,(pair_mem_prod.mp (fn.1 l)).2,_,tx,h,l⟩
  obtain ⟨p,pm,pf,c⟩ := internal_choice W ac jm ym m all
  have use (i t z) (h : pair i t ∈ g) (l : pair t z ∈ f) : pair i z ∈ p := by
    have ij := (pair_mem_prod.mp (gf.1 h)).1
    obtain ⟨w,u,_⟩ := pf.2 i ij
    obtain ⟨s,sx,d,r⟩ := c _ _ u
    have e := (gf.2 _ ij).unique h d
    exact (fn.2 _ sx).unique r (e ▸ l) ▸ u
  refine ⟨_,jm,_,pm,step,pf,⟨_,oj,empty,use _ _ _ gx xa⟩,use _ _ _ gy yb,?_⟩
  intro i hi k hk next s _ t _ h l
  obtain ⟨z,zx,q,r⟩ := c _ _ h
  obtain ⟨w,wx,u,v⟩ := c _ _ l
  rcases adj _ hi _ hk next _ zx _ wx q u with eq|e
  · exact .inl ((fn.2 _ zx).unique r (eq.symm ▸ v))
  exact .inr (hom _ _ _ _ r v e)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Padding
end
