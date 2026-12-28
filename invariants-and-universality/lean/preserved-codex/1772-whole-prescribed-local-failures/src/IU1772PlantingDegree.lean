import IU1772PlantingChild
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


theorem second_bound (W : Space N) (um : U ∈ N) (v : Indexed N V)
    (sub : ∀ x ∈ U, ∃ i ∈ N, ∃ j ∈ V, x = pair i j)
    (single : ∀ a b j, pair a j ∈ U → pair b j ∈ U → a = b) : Below N U V := by
  have c := two um v.1
  have m := relation W um v.1 c (fun x y => ∃ i ∈ N, x = pair i y)
    (Test.ex (Test.pairIs W Slot.new Slot.new.up Slot.new.up.up))
  refine thin_relation W um v m ?_ ?_
  · intro x h
    obtain ⟨i,l,j,g,rfl⟩ := sub x h
    exact ⟨j,g,rel_pair.mpr ⟨h,g,i,l,rfl⟩⟩
  intro x y j h g
  obtain ⟨u,_,a,_,rfl⟩ := rel_pair.mp h
  obtain ⟨v,_,b,_,rfl⟩ := rel_pair.mp g
  exact congrArg (fun i => pair i j) (single _ _ _ u v)

variable (pl : Planted N r O t k Y Z I D F P U A H K E)
include pl

theorem high_children (a : pair x u ∈ E) (l : ¬ Light N r D t x) :
    ∃ b ∈ r, Infinite N b ∧ Below N b (payload r D x) ∧
      Below N (kids N r O t k Y Z I u) b := by
  have d := pl.host
  have W := d.space
  obtain ⟨xr,h⟩ := pair_mem_prod.mp (pl.sub a)
  have cm := kids_mem d (W.down (Events.pool_mem d.toStock) h)
  obtain ⟨n,_,p,_,v,_,s,_,rfl⟩ := pool_view h
  obtain ⟨b,br,i,kb,g,f⟩ := high_only d.toStock pl.marks xr l (parts pl a).2.2.1
  have t := token_bound d.toStock br i kb
  refine ⟨_,br,i,g,compose_injections W cm t.1 (W.down d.rm br)
    (second_bound W cm (d.ac _ t.1) ?_ ?_) t.2⟩
  · intro y h
    obtain ⟨v,o⟩ := mem_sep.mp h
    obtain ⟨j,jo,q,qr,m,_,z,hz,rfl⟩ := pool_view v
    exact ⟨_,W.pairing (W.down d.om jo) (W.down d.rm qr),_,
      pair_mem_prod.mpr ⟨f _ _ (arrow_read o).2.2,hz⟩,rfl⟩
  intro y z j h g
  obtain ⟨u,o⟩ := mem_sep.mp h
  obtain ⟨v,w⟩ := mem_sep.mp g
  obtain ⟨j₁,_,q₁,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp u).1
  obtain ⟨j₂,_,q₂,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp v).1
  obtain ⟨m,_,s,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp u).2
  obtain ⟨l,h,_⟩ := arrow_read o
  obtain ⟨l',h',_⟩ := arrow_read w
  exact congrArg₂ pair ((step_one l).trans (step_one l').symm) (single_value d.inj.1 h h')

end MixedBV.Ground.Relative.Native.Signed.Fusion.Planting
end
