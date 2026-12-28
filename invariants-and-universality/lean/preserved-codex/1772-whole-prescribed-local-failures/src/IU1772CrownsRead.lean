import IU1772CrownsSmall
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' e' d' : α → ZFSet.{u}}
variable {O' : α → ZFSet.{u}}

def unionAtTest (W : Space N) (X : Slot ctx X') (I : Slot ctx I') (R : Slot ctx R')
    (s : Slot ctx s') :
    Test ctx (fun v => s' v = collect (X' v) (I' v) (R' v)) := by
  apply (Test.all (Test.iff (Test.mem Slot.new s.up) (Test.and (Test.mem Slot.new X.up) (Test.someIn W I.up (Test.edge W Slot.new Slot.new.up R.up.up))))).iff_of
  intro v h
  constructor
  · intro e
    ext z
    rw [collect_iff]
    exact ⟨fun l => (e _ (W.down (s.2 _ h).2 l)).mp l,
      fun l => (e _ (W.down (X.2 _ h).2 l.1)).mpr l⟩
  intro e z _
  rw [show s' v = _ from e,collect_iff]

def rimTest (W : Space N) (r : Slot ctx r') (O : Slot ctx O') (D : Slot ctx D') (X : Slot ctx X')
    (R : Slot ctx R') (b : Slot ctx b') (c : Slot ctx c') (x : Slot ctx x') (s : Slot ctx s') :
    Test ctx (fun v => s' v = rim N (r' v) (O' v) (D' v) (X' v) (R' v) (b' v) (c' v) (x' v)) := by
  apply (Test.ex (Test.and (webTest W r.up D.up X.up R.up b.up c.up Slot.new) (Test.ex (Test.and (patchTest W O.up.up r.up.up Slot.new.up x.up.up Slot.new) (unionAtTest W r.up.up Slot.new D.up.up s.up.up))))).iff_of
  intro v h
  constructor
  · rintro ⟨e,_,k,i,_,l,p⟩
    have q : e = web N (r' v) (D' v) (X' v) (R' v) (b' v) (c' v) := k
    have t : i = patch N (O' v) (r' v) e (x' v) := l
    subst i e
    exact p
  intro e
  have m := web_mem W (r.2 _ h).2 (D.2 _ h).2 (X.2 _ h).2 (R.2 _ h).2 (b.2 _ h).2 (c.2 _ h).2
  exact ⟨_,m,rfl,_,patch_mem W (O.2 _ h).2 (r.2 _ h).2 m (x.2 _ h).2,rfl,e⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
