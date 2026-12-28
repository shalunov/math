import IU1772FiltrationPaths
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


def slices (N r O A b : ZFSet.{u}) :=
  pairSep (fun n x => ∃ y ∈ b, Relative.Walk N r (steps N r b A) n y x) O r

variable (d : LimitBase N r O) (n₀ : NumbersAt N r D A)
include d n₀

theorem light_steps (br : b ∈ r) (xr : x ∈ r) : Light N r (steps N r b A) b x := by
  have W := d.space
  have bm := W.down d.rm br
  have m := payload_mem' W d.rm (steps_mem W d.rm bm n₀.am) (W.down d.rm xr)
  obtain ⟨c,_,g,e⟩ := n₀.entries _ xr
  refine ⟨_,m,Padding.neighbors,thin_relation W m (d.ac _ bm) (count_entry W n₀ e) ?_
    (n₀.value _ _ _ e).2.2.2⟩
  intro y h
  obtain ⟨_,_,_,_,f,_,p,i,k,v⟩ := rel_pair.mp (payload_iff.mp h).2
  have eq := (pair_inj.mp (n₀.unique _ _ _ p e)).2
  subst f
  exact ⟨_,k,v⟩

theorem tier_size (br : b ∈ r) (ib : Infinite N b) (sq : Below N (prod b b) b) :
    Below N (tier N r O A b) b := by
  have W := d.space
  have bm := W.down d.rm br
  have em := steps_mem W d.rm bm n₀.am
  have v := (two em bm).cons d.rm
  have sm : slices N r O A b ∈ N :=
    relation W d.om d.rm v _
      (Test.someIn W (parameter v 2).up.up (Test.Walk W (parameter v 0).up.up.up (parameter v 1).up.up.up Slot.new.up.up Slot.new Slot.new.up))
  have eq : tier N r O A b = collect r O (slices N r O A b) := by
    ext x
    unfold tier Planting.span
    rw [mem_sep,collect_iff]
    refine and_congr_right fun h => ?_
    exact ⟨fun ⟨_,k,_,l,g⟩ => ⟨_,l,rel_pair.mpr ⟨l,h,_,k,g⟩⟩,fun ⟨i,l,a⟩ => by
      obtain ⟨_,_,_,k,g⟩ := rel_pair.mp a
      exact ⟨_,k,i,l,g⟩⟩
  rw [eq]
  refine Regions.combine W d.ac bm sq d.om (identity_below W d.om (digits_sub d.digits ib))
    d.rm sm ?_
  intro i hi
  obtain ⟨n,rfl⟩ := (d.digits.2 i).mp hi
  clear hi
  have pm (n : Nat) := payload_mem' W d.rm sm (W.down d.om (d.digits.mem n))
  induction n with
  | zero =>
    refine identity_below W (pm 0) ?_
    intro x h
    obtain ⟨_,_,y,yb,w⟩ := rel_pair.mp (payload_iff.mp h).2
    exact zero_end w ▸ yb
  | succ n ih =>
    have lm := lanes_mem W d.rm em bm
    have sz := Regions.combine W d.ac bm sq (pm n) ih d.rm lm
      (fun _ k => lanes_below d em br ib (payload_iff.mp k).1)
    refine restrict_below W (pm (n+1)) (collect_mem W d.rm (pm n) lm) bm ?_ sz
    intro x h
    obtain ⟨xr,u⟩ := payload_iff.mp h
    obtain ⟨_,_,y,yb,w⟩ := rel_pair.mp u
    obtain ⟨z,zr,p,q⟩ := peel W d.rm w
    exact collect_iff.mpr ⟨xr,z,payload_iff.mpr ⟨zr,rel_pair.mpr ⟨d.digits.mem n,zr,y,yb,p⟩⟩,
      rel_pair.mpr ⟨zr,xr,light_steps d n₀ br zr,q⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
