import IU1772PlantingTotal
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


variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem at_level (e : pair x u ∈ E) (h : pair x n ∈ F) : ∃ q m s, u = pack n q m s := by
  obtain ⟨j,_,p,_,a,_,z,_,rfl⟩ := pool_view (pair_mem_prod.mp (pl.sub e)).2
  have eq := single_value pl.marks.fn (parts pl e).1 h
  subst j
  exact ⟨_,_,_,rfl⟩

theorem one_at {j : Nat} (h : pair x (num j) ∈ F) (e : pair x u ∈ E)
    (g : pair x v ∈ E) : u = v := by
  induction j generalizing x u v with
  | zero =>
    obtain ⟨q,m,s,rfl⟩ := at_level pl e h
    obtain ⟨p,a,b,rfl⟩ := at_level pl g h
    have l := parts pl e
    have w := parts pl g
    rw [root_key pl e,root_key pl g,single_value pl.marks.kf l.2.1 w.2.1,
      single_value pl.hf l.2.2.1 w.2.2.1]
  | succ j ih =>
    obtain ⟨q,m,s,rfl⟩ := at_level pl e h
    obtain ⟨p,a,b,rfl⟩ := at_level pl g h
    obtain ⟨y,l,t,_,pr,k,f⟩ := pred_key pl e
    obtain ⟨z,w,n,_,pr',k',_⟩ := pred_key pl g
    have eq := single_value pl.marks.pf pr' pr
    subst z
    have eq := ih f n t
    subst w
    have l := parts pl e
    have w := parts pl g
    rw [single_value pl.host.inj.1 k k',single_value pl.marks.kf l.2.1 w.2.1,
      single_value pl.hf l.2.2.1 w.2.2.1]

theorem fn : IsFunc r (Events.pool O r t Y Z) E := by
  refine ⟨pl.sub,?_⟩
  intro x xr
  obtain ⟨n,l,_⟩ := pl.marks.fn.2 _ xr
  obtain ⟨j,rfl⟩ := (pl.host.digits.2 _).mp (pair_mem_prod.mp (pl.marks.fn.1 l)).2
  obtain ⟨v,g⟩ := total_at pl l
  exact ⟨_,g,fun _ h => one_at pl l h g⟩

theorem inj_at {j : Nat} (e : pair x (pack (num j) q m s) ∈ E)
    (g : pair y (pack (num j) q m s) ∈ E) : x = y := by
  induction j generalizing x y q m s with
  | zero => exact (root_key pl e).symm.trans (root_key pl g)
  | succ j ih =>
    obtain ⟨a,u,h,ne,p,l,f⟩ := pred_key pl e
    obtain ⟨b,v,w,n,p',l',_⟩ := pred_key pl g
    have eq := pl.host.inj.2 _ _ _ l' l
    subst v
    obtain ⟨q,m,s,rfl⟩ := at_level pl h f
    have eq := ih w h
    subst b
    have u := parts pl e
    have v := parts pl g
    exact siblings pl.host.toStock pl.marks p p' ne n u.2.2.1 u.2.1 v.2.2.1 v.2.1

theorem injection : Injects r (Events.pool O r t Y Z) E := by
  refine ⟨fn pl,?_⟩
  intro x y u e g
  obtain ⟨n,no,q,_,m,_,s,_,rfl⟩ := pool_view (pair_mem_prod.mp (pl.sub e)).2
  obtain ⟨j,rfl⟩ := (pl.host.digits.2 _).mp no
  exact inj_at pl e g

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
