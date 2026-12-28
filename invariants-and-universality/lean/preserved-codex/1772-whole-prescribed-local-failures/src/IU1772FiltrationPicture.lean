import IU1772FiltrationEntry
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def ImageAt (N r O D A U b f : ZFSet.{u}) :=
  ∃ H ∈ N, pair b H ∈ U ∧ Relative.Induced N (tier N r O A b) D b H f

def StagePicture (N r O k D A U b z : ZFSet.{u}) :=
  Field z fun j f => j ∈ b ∧ ImageAt N r O D A U b f ∧
    ∃ a ∈ r, Band N r k a b ∧ ∀ x ∈ r, x ∈ tier N r O A a → ∀ i ∈ b, pair x i ∈ f → i ∈ j

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' r' A' F' D' U' O' h' x' y' k' Z' : α → ZFSet.{u}}

def siteTest (W : Space N) (r : Slot ctx r') (O : Slot ctx O') (A : Slot ctx A')
    (b : Slot ctx b') (x : Slot ctx x') :
    Test ctx (fun v => x' v = tier N (r' v) (O' v) (A' v) (b' v)) := by
  apply (Test.all (Test.iff (Test.mem Slot.new x.up) (tierInTest W r.up O.up A.up b.up Slot.new))).iff_of
  intro v h
  constructor
  · intro e
    ext y
    refine ⟨fun g => (e _ (W.down (x.2 _ h).2 g)).mp g,fun g => ?_⟩
    have ym := W.down (tier_mem W (r.2 _ h).2 (O.2 _ h).2 (A.2 _ h).2 (b.2 _ h).2) g
    exact (e _ ym).mpr g
  intro e y _
  exact iff_of_eq (congrArg (fun a => y ∈ a) e)

def imageAtTest (W : Space N) (r : Slot ctx r') (O : Slot ctx O') (D : Slot ctx D')
    (A : Slot ctx A') (U : Slot ctx U') (b : Slot ctx b') (f : Slot ctx F') :
    Test ctx (fun v => ImageAt N (r' v) (O' v) (D' v) (A' v) (U' v) (b' v) (F' v)) := by
  apply (Test.ex (Test.and (Test.edge W b.up Slot.new U.up) (Test.ex (Test.and (siteTest W r.up.up O.up.up A.up.up b.up.up Slot.new) (Test.Induced W Slot.new D.up.up b.up.up Slot.new.up f.up.up))))).iff_of
  intro v l
  constructor
  · rintro ⟨H,m,e,x,_,a,g⟩
    have eq : x = tier N (r' v) (O' v) (A' v) (b' v) := a
    subst x
    exact ⟨_,m,e,g⟩
  rintro ⟨H,m,e,g⟩
  exact ⟨_,m,e,_,tier_mem W (r.2 _ l).2 (O.2 _ l).2 (A.2 _ l).2 (b.2 _ l).2,rfl,g⟩

variable (d : Atlas N r O t k Δ T U I)
include d
variable (fl : Flow N r O k D A F)
include fl

theorem picture_mem (ym : Y ∈ N) :
    pairSep (StagePicture N r O k D A U) (bands N r k) (prod r Y) ∈ N := by
  have W := d.space
  have tr : Transitive N := fun _ h _ l => W.down h l
  have v := ((((two fl.nums.am d.localGraphs.um).cons fl.dm).cons (km d.toCut)).cons d.om).cons d.rm
  refine relation W (bands_mem d.toCut) (W.prod d.rm ym) v _ ?_
  refine fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) j f =>
    j ∈ w.2.1 ∧ ImageAt N r O D A U w.2.1 f ∧ ∃ a ∈ r, Band N r k a w.2.1 ∧
     ∀ x ∈ r, x ∈ tier N r O A a → ∀ i ∈ w.2.1, pair x i ∈ f → i ∈ j) ?_
  exact (Test.and (Test.mem Slot.new.up Slot.new.up.up.up) (Test.and (imageAtTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up (parameter v 5).up.up.up.up Slot.new.up.up.up Slot.new) (Test.someIn W (parameter v 0).up.up.up.up (Test.and (bandTest W (parameter v 0).up.up.up.up.up (parameter v 2).up.up.up.up.up Slot.new Slot.new.up.up.up.up) (Test.every W (parameter v 0).up.up.up.up.up (Test.imp (tierInTest W (parameter v 0).up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up (parameter v 4).up.up.up.up.up.up Slot.new.up Slot.new) (Test.every W Slot.new.up.up.up.up.up (Test.imp (Test.edge W Slot.new.up Slot.new Slot.new.up.up.up) (Test.mem Slot.new Slot.new.up.up.up.up)))))))))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
