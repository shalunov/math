import IU1772PlantingFunction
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

theorem planted_parent {j : Nat} (e : pair y (pack (num (j+1)) q m s) ∈ E) :
    ∃ x u, pair x u ∈ E ∧ pair y x ∈ P ∧ pair y x ∈ D ∧ Arrow N r k I u (pack (num (j+1)) q m s) := by
  obtain ⟨x,u,h,ne,p,l,f⟩ := pred_key pl e
  obtain ⟨a,b,c,rfl⟩ := at_level pl h f
  obtain ⟨g,w,z,_⟩ := parts pl e
  have d := pl.host
  have W := d.space
  have data {i p m s} (v : pack i p m s ∈ Events.pool O r t Y Z) :
      i ∈ N ∧ p ∈ N ∧ m ∈ N ∧ s ∈ N := by
    obtain ⟨⟨i,p⟩,m,s⟩ := pool_iff.mp v
    exact ⟨W.down d.om i,W.down d.rm p,W.down d.rm m,W.down (states_fit d.toStock).1 s⟩
  obtain ⟨i',a',b',c'⟩ := data (pair_mem_prod.mp (pl.sub h)).2
  obtain ⟨n',q',m',s'⟩ := data (pair_mem_prod.mp (pl.sub e)).2
  have test := permitted d.toStock pl.marks p ne (parts pl h).2.2.1 z w
  exact ⟨_,_,h,p,(back_step pl.marks.toParents g p).1,rows_iff.mpr
    ⟨i',a',b',c',rows_iff.mpr ⟨n',q',m',s',num_step j,l,test⟩⟩⟩

theorem up (e : pair y v ∈ E) (a : Arrow N r k I u v) :
    ∃ x, pair x u ∈ E ∧ pair y x ∈ D := by
  obtain ⟨n,no,q,_,m,_,s,_,rfl⟩ := pool_view (pair_mem_prod.mp (pl.sub e)).2
  obtain ⟨j,rfl⟩ := (pl.host.digits.2 _).mp no
  cases j with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,w⟩ := a
    exact (notMem_empty _ (rows_iff.mp w).2.2.2.2.1.1).elim
  | succ j =>
    obtain ⟨x,w,h,_,l,t⟩ := planted_parent pl e
    have eq := only_parent pl.host t a
    subst w
    exact ⟨_,h,l⟩

theorem down (h : pair x u ∈ E) (e : pair y v ∈ E) (p : pair y x ∈ P)
    (ne : x ≠ y) : Arrow N r k I u v := by
  obtain ⟨n,no,q,_,m,_,s,_,rfl⟩ := pool_view (pair_mem_prod.mp (pl.sub e)).2
  obtain ⟨j,rfl⟩ := (pl.host.digits.2 _).mp no
  cases j with
  | zero => exact (ne (back_zero pl.marks.toParents (parts pl e).1 p).symm).elim
  | succ j =>
    obtain ⟨z,w,g,l,_,a⟩ := planted_parent pl e
    have eq := single_value pl.marks.pf l p
    subst z
    have eq := single_value (fn pl) g h
    subst w
    exact a

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
