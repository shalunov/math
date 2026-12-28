import IU1772PatchesSize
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


def pieces (N r t D P : ZFSet.{u}) :=
  pairSep (fun x y => pair x y ∈ D ∧
    ((pair y x ∈ P ∧ Light N r D t x) ∨ (pair x y ∈ P ∧ Light N r D t y))) r r

theorem pieces_mem (d : Parents N r O D F P) (mt : t ∈ N) : pieces N r t D P ∈ N := by
  have W := d.space
  have v := ((two d.dm d.pm).cons mt).cons d.rm
  exact relation W d.rm d.rm v _
    (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 2).up.up) (Test.or (Test.and (Test.edge W Slot.new Slot.new.up (parameter v 3).up.up) (lightTest W (parameter v 0).up.up (parameter v 2).up.up (parameter v 1).up.up Slot.new.up)) (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 3).up.up) (lightTest W (parameter v 0).up.up (parameter v 2).up.up (parameter v 1).up.up Slot.new))))

theorem pieces_simple (d : Parents N r O D F P) : Simple r (pieces N r t D P) := by
  refine ⟨fun _ h => mem_prod.mp (rel_sub h),?_⟩
  intro x hx
  refine ⟨fun h => (d.simple.2 _ hx).1 (rel_pair.mp h).2.2.1,?_⟩
  intro y hy
  have e := (d.simple.2 _ hx).2 _ hy
  rw [pieces,rel_pair,rel_pair]
  exact ⟨fun ⟨_,_,q,k⟩ => ⟨hy,hx,e.mp q,k.symm⟩,fun ⟨_,_,q,k⟩ => ⟨hx,hy,e.mpr q,k.symm⟩⟩

theorem light_all (d : PaletteBound.Cut N r O t k) (p : Parents N r O D F P)
    (h : x ∈ r) : Light N r (pieces N r t D P) t x := by
  have W := d.space
  have m := payload_mem' W d.rm (pieces_mem p (tm d)) (W.down d.rm h)
  refine ⟨_,m,Padding.neighbors,?_⟩
  by_cases a : Light N r D t x
  · obtain ⟨B,bm,u,i⟩ := a
    refine restrict_below W m bm (tm d) ?_ i
    intro y l
    obtain ⟨yr,z⟩ := payload_iff.mp l
    exact (u.2 _ yr).mpr (rel_pair.mp z).2.2.1
  have j {z} (e : z ∈ payload r (pieces N r t D P) x) : pair x z ∈ P :=
    ((rel_pair.mp (payload_iff.mp e).2).2.2.2.resolve_left (fun q => a q.2)).1
  refine ⟨_,W.prod m (singleton_mem W (empty_mem W d.rm)),⟨?_,?_⟩,?_⟩
  · intro z b
    obtain ⟨w,u,y,l,rfl⟩ := mem_prod.mp b
    exact pair_mem_prod.mpr ⟨u,(mem_singleton.mp l).symm ▸ t0 d⟩
  · exact fun _ u => ⟨_,pair_mem_prod.mpr ⟨u,mem_singleton.mpr rfl⟩,
      fun _ w => mem_singleton.mp (pair_mem_prod.mp w).2⟩
  exact fun _ _ _ b c => single_value p.pf (j (pair_mem_prod.mp b).1) (j (pair_mem_prod.mp c).1)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Patches
end
