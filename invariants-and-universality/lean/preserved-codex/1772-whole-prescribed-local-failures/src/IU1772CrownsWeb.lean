import IU1772TrimmingProduct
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

def Active (N X R b c x : ZFSet.{u}) :=
  ∃ y ∈ X, pair x y ∈ R ∧ ∃ v ∈ c, Info N y b v

def web (N r D X R b c : ZFSet.{u}) :=
  pairSep (fun x y => pair x y ∈ D ∧ Active N X R b c x ∧ Active N X R b c y) r r

def cluster (N r O D X R b c x : ZFSet.{u}) :=
  patch N O r (web N r D X R b c) x

def rim (N r O D X R b c x : ZFSet.{u}) :=
  collect r (cluster N r O D X R b c x) D

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' e' d' : α → ZFSet.{u}}

def activeTest (W : Space N) (X : Slot ctx X') (R : Slot ctx R') (b : Slot ctx b')
    (c : Slot ctx c') (x : Slot ctx x') :
    Test ctx (fun v => Active N (X' v) (R' v) (b' v) (c' v) (x' v)) :=
  (Test.someIn W X (Test.and (Test.edge W x.up Slot.new R.up) (Test.someIn W c.up (infoTest W Slot.new.up b.up.up Slot.new))))

def webTest (W : Space N) (r : Slot ctx r') (D : Slot ctx D') (X : Slot ctx X') (R : Slot ctx R')
    (b : Slot ctx b') (c : Slot ctx c') (s : Slot ctx s') :
    Test ctx (fun v => s' v = web N (r' v) (D' v) (X' v) (R' v) (b' v) (c' v)) :=
  relTest W r r s (fun v x y => pair x y ∈ D' v ∧ Active N (X' v) (R' v) (b' v) (c' v) x ∧
    Active N (X' v) (R' v) (b' v) (c' v) y)
    (Test.and (Test.edge W Slot.new.up Slot.new D.up.up.up) (Test.and (activeTest W X.up.up.up R.up.up.up b.up.up.up c.up.up.up Slot.new.up) (activeTest W X.up.up.up R.up.up.up b.up.up.up c.up.up.up Slot.new)))

theorem web_mem (W : Space N) (rm : r ∈ N) (dm : D ∈ N) (xm : X ∈ N) (m : R ∈ N)
    (bm : b ∈ N) (cm : c ∈ N) : web N r D X R b c ∈ N := by
  have v := (((two bm cm).cons m).cons xm).cons dm
  exact relation W rm rm v _
    (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 0).up.up) (Test.and (activeTest W (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up Slot.new.up) (activeTest W (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up Slot.new)))

theorem web_simple (s : Simple r D) : Simple r (web N r D X R b c) := by
  refine ⟨fun _ h => mem_prod.mp (rel_sub h),?_⟩
  intro x xr
  refine ⟨fun h => (s.2 _ xr).1 (rel_pair.mp h).2.2.1,?_⟩
  intro y yr
  have eq := (s.2 _ xr).2 _ yr
  rw [web,rel_pair,rel_pair]
  exact ⟨fun ⟨_,_,g,h,l⟩ => ⟨yr,xr,eq.mp g,l,h⟩,fun ⟨_,_,g,h,l⟩ => ⟨xr,yr,eq.mpr g,l,h⟩⟩

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr

theorem cluster_mem (bm : b ∈ N) (cm : c ∈ N) (xm : x ∈ N) :
    cluster N r O D X R b c x ∈ N :=
  patch_mem d.space d.om d.rm (web_mem d.space d.rm dr.dm d.cv.xm dr.rm bm cm) xm

theorem rim_mem (bm : b ∈ N) (cm : c ∈ N) (xm : x ∈ N) :
    rim N r O D X R b c x ∈ N :=
  collect_mem d.space d.rm (cluster_mem d dr bm cm xm) dr.dm

theorem rim_contains (e : pair x y ∈ D) : y ∈ rim N r O D X R b c x := by
  obtain ⟨xr,yr⟩ := pair_mem_prod.mp (mem_prod.mpr (dr.simple.1 _ e))
  exact collect_iff.mpr ⟨yr,_,patch_self d.space d.digits d.rm xr,e⟩

theorem rim_agree (e : pair x y ∈ D) (xg : Active N X R b c x) (yg : Active N X R b c y) :
    rim N r O D X R b c x = rim N r O D X R b c y := by
  obtain ⟨xr,yr⟩ := pair_mem_prod.mp (mem_prod.mpr (dr.simple.1 _ e))
  unfold rim cluster
  rw [same_patch d.space d.digits d.rm (web_simple dr.simple)
    (show pair x y ∈ web N r D X R b c from rel_pair.mpr ⟨xr,yr,e,xg,yg⟩)]

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
