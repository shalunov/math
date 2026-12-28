import IU1772IsometriesReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem through (W : Space N) (xm : X ∈ N) (ym : Y ∈ N) (zm : Z ∈ N)
    (fm : f ∈ N) (gm : g ∈ N) (a : Isometric N X D Y E f) (b : Isometric N Y E Z H g) :
    ∃ p ∈ N, Isometric N X D Z H p := by
  let v := (two fm gm).cons ym
  let Q (x z : ZFSet.{u}) := ∃ y ∈ Y, pair x y ∈ f ∧ pair y z ∈ g
  have m := relation W xm zm v Q (Test.someIn W (parameter v 0).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
      (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  have A := a.1.1.1
  have B := b.1.1.1
  refine ⟨_,m,⟨⟨⟨⟨rel_sub,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,k,_⟩ := A.1.2 _ hx
    have hy := (pair_mem_prod.mp (A.1.1 k)).2
    obtain ⟨z,l,_⟩ := B.1.2 _ hy
    refine ⟨_,rel_pair.mpr ⟨hx,(pair_mem_prod.mp (B.1.1 l)).2,_,hy,k,l⟩,?_⟩
    intro w e
    obtain ⟨_,_,q,_,s,t⟩ := rel_pair.mp e
    have eq := single_value A.1 s k
    subst q
    exact single_value B.1 t l
  · intro x v z h l
    obtain ⟨_,_,y,_,p,q⟩ := rel_pair.mp h
    obtain ⟨_,_,w,_,u,t⟩ := rel_pair.mp l
    exact A.2 _ _ _ p (B.2 _ _ _ t q ▸ u)
  · intro x hx v hv y hy w hw l t
    obtain ⟨_,_,i,hi,p,q⟩ := rel_pair.mp l
    obtain ⟨_,_,j,hj,r,s⟩ := rel_pair.mp t
    exact (a.1.1.2 _ hx _ hv _ hi _ hj p r).trans (b.1.1.2 _ hi _ hj _ hy _ hw q s)
  · intro x hx z hz l
    obtain ⟨_,_,y,hy,p,q⟩ := rel_pair.mp l
    obtain ⟨u,um,v,vm,k,n,w⟩ := a.1.2 _ hx _ hy p
    obtain ⟨s,_,t,tm,j,o,r⟩ := b.1.2 _ hy _ hz q
    have sv := (neighborhood_eq j).trans (neighborhood_eq n).symm
    exact ⟨_,um,_,tm,k,o,compose_injections W tm vm um (sv ▸ r) w⟩
  intro x hx v hv y hy w hw n nm l t fin
  obtain ⟨_,_,i,hi,p,q⟩ := rel_pair.mp l
  obtain ⟨_,_,j,hj,r,s⟩ := rel_pair.mp t
  exact (a.2 _ hx _ hv _ hi _ hj n nm p r fin).trans (b.2 _ hi _ hj _ hy _ hw n nm q s fin)

theorem forest_one (d : PaletteBound.Cut N r O t k) : Minimum N .forest r {∅} := by
  obtain ⟨Y,Z,I,b⟩ := tree d
  obtain ⟨xm,fm,l⟩ := forest_host b
  have W := d.space
  refine one_answer W d.rm xm fm l ⟨_,d.rm,_,empty_mem W d.rm,empty_forest d.toLimitBase⟩ ?_
  intro X m D dm g
  obtain ⟨_,f,u,j⟩ := guest_bound .forest g
  have pm := pad_mem W m dm d.rm u
  obtain ⟨v,w⟩ := Padding.admissible d.toLimitBase .forest m dm g u j
  obtain ⟨_,_,_,_,_,_,_,p⟩ := Planting.plant b pm v
  exact through W m d.rm xm u p.em w (isometric p)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Isometries
end
