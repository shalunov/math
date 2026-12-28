import IU1772PlantingGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


structure Planted (N r O t k Y Z I D F P U A H K E : ZFSet.{u}) : Prop where
  host : Tree N r O t k Y Z I
  marks : Marking N r O t D F P U A H K
  hf : IsFunc r (states t Y Z) H
  em : E ∈ N
  sub : E ⊆ prod r (Events.pool O r t Y Z)
  read : ∀ y v, pair y v ∈ E ↔ y ∈ r ∧ v ∈ Events.pool O r t Y Z ∧
    (Begin N F H K y v ∨ ∃ x u, pair x u ∈ E ∧ Hop N F P H K I x u y v)

theorem plant (d : Tree N r O t k Y Z I) (dm : D ∈ N) (guest : ForestGraph N r r D) :
    ∃ F P U A H K E, Planted N r O t k Y Z I D F P U A H K E := by
  obtain ⟨F,P,U,A,H,K,p,h⟩ := marking d.toStock dm guest
  have W := d.space
  have xm := Events.pool_mem d.toStock
  let E := graph N O r F P H K I (Events.pool O r t Y Z)
  have sub : E ⊆ prod r (Events.pool O r t Y Z) := by
    unfold E graph span
    intro _ e
    exact (mem_sep.mp e).1
  refine ⟨_,_,_,_,_,_,_,d,p,h,graph_mem d p,sub,?_⟩
  intro y v
  unfold graph
  rw [span_read W d.digits (W.prod d.rm xm),pair_mem_prod]
  constructor
  · rintro ⟨⟨yr,vx⟩,l⟩
    refine ⟨yr,vx,?_⟩
    rcases l with a|⟨z,b,c⟩
    · exact .inl (rel_pair.mp a).2.2
    obtain ⟨x,xr,u,ux,rfl⟩ := mem_prod.mp (sub b)
    exact .inr ⟨x,u,b,(cmp_iff (W.down d.rm xr) (W.down xm ux)
      (W.down d.rm yr) (W.down xm vx)).mp (rel_pair.mp c).2.2⟩
  rintro ⟨yr,vx,l⟩
  refine ⟨⟨yr,vx⟩,?_⟩
  rcases l with a|⟨x,u,b,c⟩
  · exact .inl (rel_pair.mpr ⟨yr,vx,a⟩)
  obtain ⟨xr,ux⟩ := pair_mem_prod.mp (sub b)
  exact .inr ⟨_,b,rel_pair.mpr ⟨sub b,pair_mem_prod.mpr ⟨yr,vx⟩,
    (cmp_iff (W.down d.rm xr) (W.down xm ux) (W.down d.rm yr) (W.down xm vx)).mpr c⟩⟩

variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem parts (h : pair x (pack n q m s) ∈ E) :
    pair x n ∈ F ∧ pair x m ∈ K ∧ pair x s ∈ H ∧
    ((n = ∅ ∧ q = x) ∨ ∃ y v, pair y v ∈ E ∧ x ≠ y ∧ pair x y ∈ P ∧ pair v q ∈ I) := by
  rcases (pl.read _ _).mp h with ⟨_,_,a|⟨y,v,g,l⟩⟩
  · obtain ⟨_,_,_,_,f,k,s,w⟩ := rows_iff.mp a
    exact ⟨f,k,s,.inl w⟩
  obtain ⟨_,_,_,_,f,k,s,w⟩ := rows_iff.mp l
  exact ⟨f,k,s,.inr ⟨_,_,g,w⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
