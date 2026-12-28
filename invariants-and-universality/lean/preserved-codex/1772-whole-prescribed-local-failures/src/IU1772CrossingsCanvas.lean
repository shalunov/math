import IU1772CrossingsBase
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

def Info (N x b v : ZFSet.{u}) :=
  ∃ i ∈ N, ∃ j ∈ N, ∃ h ∈ N, ∃ s ∈ N, x = name b v i j h s

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' G' F' a' A' H' I' f' u' p' q' z' w' m' n' l' o' v' : α → ZFSet.{u}}

def infoTest (W : Space N) (x : Slot ctx x') (b : Slot ctx b') (v : Slot ctx v') :
    Test ctx (fun w => Info N (x' w) (b' w) (v' w)) :=
  (Test.ex (Test.ex (Test.ex (Test.ex (nameTest W b.up.up.up.up v.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new x.up.up.up.up)))))

theorem info_unique (a : Info N x b v) (e : Info N x c w) : b = c ∧ v = w := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := e
  have p := name_eq.mp h
  exact ⟨p.1,p.2.1⟩

theorem info_stack (p : Info N x b v) (h : x ∈ X) : x ∈ Badges.stack X a ↔ b ⊆ a := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := p
  exact stack_iff.trans (and_iff_right h)

structure Canvas (N r k X H : ZFSet.{u}) : Prop extends Counted N r k X where
  hm : H ∈ N
  simple : Simple X H
  total : ∀ x ∈ X, ∃ b ∈ bands N r k, ∃ v ∈ r, Info N x b v
  charge : ∀ x y b c v w, Info N x b v → Info N y c w → pair x y ∈ H → b ∈ c → c ⊆ v

structure Drawing (N r D X H R : ZFSet.{u}) : Prop where
  dm : D ∈ N
  simple : Simple r D
  rm : R ∈ N
  map : Relative.Induced N r D X H R
  exactDegree : ∀ x u b v, pair x u ∈ R → Info N u b v → Initial N v ∧
    Below N (payload r D x) v ∧ Below N v (payload r D x)

theorem canvas (d : Atlas N r O t k Δ T U I) (p : Pow N (prod r r) Y) :
    let X := raws N r k Δ T (degrees N r O) Y
    Canvas N r k X (base N r k U I X) := by
  intro X
  have W := d.space
  have m := raws_mem d p.1
  refine ⟨raw_counts d p,base_mem d m,simple_base,?_,?_⟩
  · intro x h
    obtain ⟨b,v,i,j,h',s,rfl,_,_,w,_,vr,_⟩ := raw_view h
    obtain ⟨_,_,q,l,g,t⟩ := name_mem W (W.down m h)
    exact ⟨_,(bands_iff d.sing.1.1.1).mpr ⟨_,w⟩,_,degrees_sub d vr,i,q,j,l,h',g,s,t,rfl⟩
  intro x y b c v w a e
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := e
  exact later_bound W m

theorem drawing (d : Atlas N r O t k Δ T U I) (pc : Address.Named N r O k D A F U G I X R)
    (xm : X ∈ N) : Drawing N r D X (base N r k U I X) R := by
  refine ⟨pc.dm,pc.simp,pc.rmaps,base_embedding d pc xm,?_⟩
  intro x u b v h g
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := g
  obtain ⟨_,⟨f,m,e⟩,_⟩ := assigned (pc.seen _ _ h)
  obtain ⟨i,l,j⟩ := pc.nums.value _ _ _ e
  exact ⟨i,⟨_,m,j⟩,l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
end
