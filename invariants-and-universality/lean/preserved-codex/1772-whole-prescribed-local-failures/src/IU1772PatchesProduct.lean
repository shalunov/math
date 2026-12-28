import IU1772PatchesHigh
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


structure ChartsAt (N r O t D P U : ZFSet.{u}) : Prop where
  um : U ∈ N
  charts : ∀ x ∈ r, ∃ f, pair (patch N O r (pieces N r t D P) x) f ∈ U
  unique : ∀ X f g, pair X f ∈ U → pair X g ∈ U → f = g
  maps : ∀ X f, pair X f ∈ U → Injects X t f

theorem patch_charts (d : PaletteBound.Cut N r O t k) (p : Parents N r O D F P) :
    ∃ U, ChartsAt N r O t D P U := by
  have W := d.space
  obtain ⟨Y,py⟩ := W.power d.rm
  obtain ⟨Z,pz⟩ := W.power (W.prod d.rm (tm d))
  let v := two (tm d) d.rm
  let I := ZFSet.sep (fun z => Below N z t) Y
  have im : I ∈ N := sep_mem W py.1 v _ (Test.Below W input (parameter v 0))
  have m := relation W im pz.1 v (fun x g => Injects x t g)
    (Test.inj W Slot.new.up (parameter v 0).up.up Slot.new)
  have all (X) (h : X ∈ I) : ∃ g ∈ Z, Injects X t g := by
    obtain ⟨l,g,gm,q⟩ := mem_sep.mp h
    have sub := ((py.2 _).mp l).2
    refine ⟨_,(pz.2 _).mpr ⟨gm,?_⟩,q⟩
    intro x a
    obtain ⟨u,t,v,w,rfl⟩ := mem_prod.mp (q.1.1 a)
    exact pair_mem_prod.mpr ⟨sub t,w⟩
  obtain ⟨U,um,fn,q⟩ := internal_choice W d.ac im pz.1 m all
  refine ⟨U,um,?_,fun _ _ _ => single_value fn,q⟩
  intro x h
  have e := pieces_mem p (tm d)
  have pm := patch_mem W d.om d.rm e (W.down d.rm h)
  have b := patch_size d e h (fun _ u => light_all d p u)
  exact (fn.2 _ (mem_sep.mpr ⟨(py.2 _).mpr ⟨pm,fun _ l => (patch_iff.mp l).1⟩,b⟩)).exists
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
