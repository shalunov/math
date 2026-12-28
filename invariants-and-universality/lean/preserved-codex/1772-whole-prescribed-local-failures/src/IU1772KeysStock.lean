import IU1772CrossingsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def stock (N X b c : ZFSet.{u}) := Short N c (Badges.stack X b)
def keys (N X b c : ZFSet.{u}) := prod (Badges.stack X b) (stock N X b c)

theorem key_iff : pair x s ∈ keys N X b c ↔ x ∈ Badges.stack X b ∧ s ∈ stock N X b c :=
  pair_mem_prod

theorem key_mem (W : Space N) (xm : X ∈ N) (bm : b ∈ N) (cm : c ∈ N) :
    keys N X b c ∈ N :=
  W.prod (stack_mem W xm bm) (short_mem W cm (stack_mem W xm bm))

theorem keys_sub (py : Pow N X Y) : keys N X b c ⊆ prod X Y := by
  refine sub_product (fun _ h => (mem_sep.mp h).1) ?_
  intro s h
  obtain ⟨g,m,_⟩ := short_iff.mp h
  exact (py.2 _).mpr ⟨m,fun _ l => (mem_sep.mp (g l)).1⟩

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' : α → ZFSet.{u}}

def stockTest (W : Space N) (X : Slot ctx X') (b : Slot ctx b') (c : Slot ctx c')
    (s : Slot ctx s') : Test ctx (fun v => s' v ∈ stock N (X' v) (b' v) (c' v)) := by
  apply (Test.and (Test.every W s (stackTest W X.up b.up Slot.new)) (belowTest W c s)).iff_of
  intro w h
  rw [stock,short_iff]
  exact ⟨fun ⟨k,v⟩ => ⟨fun _ g => k _ g,(s.2 _ h).2,v⟩,fun ⟨k,_,v⟩ => ⟨fun _ g => k g,v⟩⟩

def keyTest (W : Space N) (X : Slot ctx X') (b : Slot ctx b') (c : Slot ctx c')
    (y : Slot ctx y') : Test ctx (fun v => y' v ∈ keys N (X' v) (b' v) (c' v)) := by
  apply (Test.someIn W X (Test.ex (Test.and (Test.pairIs W Slot.new.up Slot.new y.up.up) (Test.and (stackTest W X.up.up b.up.up Slot.new.up) (stockTest W X.up.up b.up.up c.up.up Slot.new))))).iff_of
  intro v _
  constructor
  · rintro ⟨x,_,s,_,e,t,p⟩
    rw [show y' v = pair x s from e]
    exact key_iff.mpr ⟨t,p⟩
  intro h
  obtain ⟨x,t,s,k,e⟩ := mem_prod.mp h
  exact ⟨x,(mem_sep.mp t).1,s,(short_iff.mp k).2.1,e,t,k⟩

def keysTest (W : Space N) (X : Slot ctx X') (b : Slot ctx b') (c : Slot ctx c')
    (s : Slot ctx s') : Test ctx (fun v => s' v = keys N (X' v) (b' v) (c' v)) := by
  apply (Test.all (Test.iff (Test.mem Slot.new s.up) (keyTest W X.up b.up c.up Slot.new))).iff_of
  intro v h
  constructor
  · intro e
    ext y
    have m := key_mem W (X.2 _ h).2 (b.2 _ h).2 (c.2 _ h).2
    exact ⟨fun g => (e _ (W.down (s.2 _ h).2 g)).mp g,fun g => (e _ (W.down m g)).mpr g⟩
  intro e y _
  exact iff_of_eq (congrArg (fun a => y ∈ a) e)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
end
