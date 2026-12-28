import IU1772BallsScale
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


structure Challenges (N r O C F H A : ZFSet.{u}) : Prop extends Levels N r O C F where
  hm : H ∈ N
  am : A ∈ N
  guests : ∀ c ∈ C, ∃ D, pair c D ∈ A
  uniq : ∀ c D E, pair c D ∈ A → pair c E ∈ A → D = E
  lost : ∀ c b D, pair c b ∈ F → pair c D ∈ A → Lost N r H b D

theorem challenges (d : Levels N r O C F) (hm : H ∈ N) : ∃ A, Challenges N r O C F H A := by
  have W := d.space
  have cm := W.down d.rm d.cr
  obtain ⟨Y,py⟩ := W.power (W.prod d.rm d.rm)
  let Q (c D : ZFSet.{u}) := ∃ b ∈ r, pair c b ∈ F ∧ Lost N r H b D
  have v := (two hm d.fm).cons d.rm
  have m : pairSep Q C Y ∈ N := relation W cm py.1 v _
    (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up) (lostTest W (parameter v 0).up.up.up (parameter v 1).up.up.up Slot.new Slot.new.up)))
  have all (c) (hc : c ∈ C) : ∃ D ∈ Y, Q c D := by
    obtain ⟨b,e,_⟩ := d.fn.2 _ hc
    have br := (pair_mem_prod.mp (d.fn.1 e)).2
    obtain ⟨_,ib,no⟩ := d.size _ _ e
    obtain ⟨D,dm,l⟩ := missed d.toLimitBase d.sq hm br ib no
    refine ⟨D,(py.2 D).mpr ⟨dm,?_⟩,_,br,e,l⟩
    intro x h
    obtain ⟨i,k,j,p,rfl⟩ := l.1.1 _ h
    exact pair_mem_prod.mpr ⟨d.sing.1.1.1.1 _ br _ k,d.sing.1.1.1.1 _ br _ p⟩
  obtain ⟨A,am,fn,z⟩ := internal_choice W d.ac cm py.1 m all
  refine ⟨A,d,hm,am,fun _ k => (fn.2 _ k).exists,fun _ _ _ => single_value fn,?_⟩
  intro c b D e k
  obtain ⟨t,_,q,l⟩ := z _ _ k
  exact single_value d.fn q e ▸ l
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
