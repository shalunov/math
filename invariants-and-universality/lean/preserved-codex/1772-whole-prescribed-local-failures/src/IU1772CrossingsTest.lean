import IU1772AddressProduct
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

def Along (N U b i o : ZFSet.{u}) := ∃ H ∈ N, pair b H ∈ U ∧ pair i o ∈ H

def Via (N U I c j o l : ZFSet.{u}) :=
  ∃ g ∈ N, Locator N I c l g ∧ ∃ p ∈ c, pair p j ∈ g ∧ Along N U c p o

def Facing (N r k U I b v i j c o l z : ZFSet.{u}) :=
  (b = c ∧ Along N U b i o) ∨
  (b ∈ c ∧ Sub c v ∧ ∃ a ∈ r, Band N r k a c ∧
    ((b ∈ a ∧ pair b i ∈ z) ∨ (b = a ∧ Via N U I c j o l)))

def Faces (N r k U I x y : ZFSet.{u}) :=
  ∃ b ∈ N, ∃ v ∈ N, ∃ i ∈ N, ∃ j ∈ N, ∃ h ∈ N, ∃ s ∈ N, x = name b v i j h s ∧
  ∃ c ∈ N, ∃ w ∈ N, ∃ o ∈ N, ∃ f ∈ N, ∃ l ∈ N, ∃ z ∈ N, y = name c w o f l z ∧
    Facing N r k U I b v i j c o l z

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' G' F' a' A' H' I' f' u' p' q' z' w' m' n' l' o' v' : α → ZFSet.{u}}

def alongTest (W : Space N) (U : Slot ctx u') (b : Slot ctx b') (i : Slot ctx i') (o : Slot ctx o') :
    Test ctx (fun v => Along N (u' v) (b' v) (i' v) (o' v)) :=
  (Test.ex (Test.and (Test.edge W b.up Slot.new U.up) (Test.edge W i.up o.up Slot.new)))

def viaTest (W : Space N) (U : Slot ctx u') (I : Slot ctx I') (c : Slot ctx c')
    (j : Slot ctx j') (o : Slot ctx o') (l : Slot ctx l') :
    Test ctx (fun v => Via N (u' v) (I' v) (c' v) (j' v) (o' v) (l' v)) :=
  (Test.ex (Test.and (locTest W I.up c.up l.up Slot.new) (Test.someIn W c.up (Test.and (Test.edge W Slot.new j.up.up Slot.new.up) (alongTest W U.up.up c.up.up Slot.new o.up.up)))))

def facingTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (U : Slot ctx u')
    (I : Slot ctx I') (b : Slot ctx b') (v : Slot ctx v') (i : Slot ctx i') (j : Slot ctx j')
    (c : Slot ctx c') (o : Slot ctx o') (l : Slot ctx l') (z : Slot ctx z') :
    Test ctx (fun w => Facing N (r' w) (k' w) (u' w) (I' w) (b' w) (v' w) (i' w) (j' w)
      (c' w) (o' w) (l' w) (z' w)) :=
  (Test.or (Test.and (Test.eq b c) (alongTest W U b i o)) (Test.and (Test.mem b c) (Test.and (Test.Sub W c v) (Test.someIn W r (Test.and (bandTest W r.up k.up Slot.new c.up) (Test.or (Test.and (Test.mem b.up Slot.new) (Test.edge W b.up i.up z.up)) (Test.and (Test.eq b.up Slot.new) (viaTest W U.up I.up c.up j.up o.up l.up))))))))

def facesTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (U : Slot ctx u')
    (I : Slot ctx I') (x : Slot ctx x') (y : Slot ctx y') :
    Test ctx (fun w => Faces N (r' w) (k' w) (u' w) (I' w) (x' w) (y' w)) :=
  (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (nameTest W Slot.new.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new x.up.up.up.up.up.up) (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (nameTest W Slot.new.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new y.up.up.up.up.up.up.up.up.up.up.up.up) (facingTest W r.up.up.up.up.up.up.up.up.up.up.up.up k.up.up.up.up.up.up.up.up.up.up.up.up U.up.up.up.up.up.up.up.up.up.up.up.up I.up.up.up.up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new)))))))))))))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crossings
end
