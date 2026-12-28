import IU1772CrossingsRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def base (N r k U I X : ZFSet.{u}) :=
  pairSep (fun x y => x ≠ y ∧ (Faces N r k U I x y ∨ Faces N r k U I y x)) X X

theorem base_mem (d : Atlas N r O t k Δ T U I) (xm : X ∈ N) :
    base N r k U I X ∈ N := by
  have W := d.space
  have v := ((two d.localGraphs.um d.charts.im).cons (km d.toCut)).cons d.rm
  exact relation W xm xm v _
    (Test.and (Test.not (Test.eq Slot.new.up Slot.new)) (Test.or (facesTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up Slot.new.up Slot.new) (facesTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up Slot.new Slot.new.up)))

theorem simple_base : Simple X (base N r k U I X) := by
  refine ⟨fun _ e => mem_prod.mp (rel_sub e),?_⟩
  intro x h
  refine ⟨fun e => (rel_pair.mp e).2.2.1 rfl,?_⟩
  intro y l
  exact ⟨fun e => rel_pair.mpr ⟨l,h,(rel_pair.mp e).2.2.1.symm,(rel_pair.mp e).2.2.2.symm⟩,
    fun e => rel_pair.mpr ⟨h,l,(rel_pair.mp e).2.2.1.symm,(rel_pair.mp e).2.2.2.symm⟩⟩

theorem later_bound (W : Space N) (xm : X ∈ N)
    (e : pair (name b v i j h s) (name c w o f l z) ∈ base N r k U I X)
    (lt : b ∈ c) : c ⊆ v := by
  obtain ⟨x,y,_,g⟩ := rel_pair.mp e
  have a := W.down xm x
  have u := W.down xm y
  have ne : b ≠ c := fun eq => by subst c; exact mem_asymm lt lt
  rcases g with g|g
  · have h := (faces_read W a u).mp g
    exact fun _ m => (h.resolve_left fun h => ne h.1).2.1 _ m
  have h := (faces_read W u a).mp g
  exact (mem_asymm lt (h.resolve_left fun h => ne h.1.symm).1).elim

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Address.Named N r O k D A F U G I X R)
include pc

theorem base_embedding (xm : X ∈ N) : Relative.Induced N r D X (base N r k U I X) R := by
  refine ⟨pc.inj,?_⟩
  intro x xr y yr u ux v vx u₀ v₀
  obtain ⟨b,_,_,_,_,_,_,_,_,_,_,_,rfl,p⟩ := pc.seen _ _ u₀
  obtain ⟨c,_,_,_,_,_,_,_,_,_,_,_,rfl,q⟩ := pc.seen _ _ v₀
  have um := d.space.down xm ux
  have vm := d.space.down xm vx
  have br := (mem_sep.mp (pair_mem_prod.mp (pc.fn.1 p.1)).2).1
  have cr := (mem_sep.mp (pair_mem_prod.mp (pc.fn.1 q.1)).2).1
  rw [base,rel_pair,faces_read d.space um vm,faces_read d.space vm um,
    facing_read d pc u₀ v₀,facing_read d pc v₀ u₀,← (pc.simp.2 _ xr).2 _ yr]
  constructor
  · intro e
    refine ⟨ux,vx,fun h => (pc.simp.2 _ xr).1 ?_,?_⟩
    · have k := pc.inj.2 _ _ _ u₀ (h.symm ▸ v₀)
      exact k.symm ▸ e
    rcases d.sing.1.1.1.2.2 _ br _ cr with l|l|l
    · exact .inl ⟨e,.inr l⟩
    · exact .inl ⟨e,.inl l⟩
    exact .inr ⟨e,.inr l⟩
  exact fun h => h.2.2.2.elim And.left And.left

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
end
