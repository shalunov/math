import IU1772CanopyProduct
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


def Direct (N b A x y : ZFSet.{u}) :=
  ∃ c ∈ N, ∃ g ∈ N, Entry A x c g ∧ ∃ i ∈ b, pair y i ∈ g

def steps (N r b A : ZFSet.{u}) := pairSep (Direct N b A) r r

def tier (N r O A b : ZFSet.{u}) := Planting.span N O r b (steps N r b A)

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' r' A' F' D' U' O' h' x' y' k' Z' : α → ZFSet.{u}}

def directTest (W : Space N) (b : Slot ctx b') (A : Slot ctx A') (x : Slot ctx x')
    (y : Slot ctx y') : Test ctx (fun v => Direct N (b' v) (A' v) (x' v) (y' v)) :=
  (Test.ex (Test.ex (Test.and (entryTest W A.up.up x.up.up Slot.new.up Slot.new) (Test.someIn W b.up.up (Test.edge W y.up.up.up Slot.new Slot.new.up)))))

theorem steps_mem (W : Space N) (rm : r ∈ N) (bm : b ∈ N) (am : A ∈ N) :
    steps N r b A ∈ N :=
  relation W rm rm (two bm am) _ (directTest W (parameter (two bm am) 0).up.up (parameter (two bm am) 1).up.up Slot.new.up Slot.new)

theorem tier_mem (W : Space N) (rm : r ∈ N) (om : O ∈ N) (am : A ∈ N) (bm : b ∈ N) :
    tier N r O A b ∈ N := span_mem W om rm bm (steps_mem W rm bm am)

theorem tier_iff (W : Space N) (rm : r ∈ N) (o : Digits O) :
    x ∈ tier N r O A b ↔ x ∈ r ∧ (x ∈ b ∨ ∃ y ∈ tier N r O A b, pair y x ∈ steps N r b A) :=
  span_read W o rm

def stepsTest (W : Space N) (r : Slot ctx r') (b : Slot ctx b') (A : Slot ctx A')
    (x : Slot ctx x') : Test ctx (fun v => x' v = steps N (r' v) (b' v) (A' v)) :=
  relTest W r r x (fun v => Direct N (b' v) (A' v)) (directTest W b.up.up.up A.up.up.up Slot.new.up Slot.new)

def tierInTest (W : Space N) (r : Slot ctx r') (O : Slot ctx O') (A : Slot ctx A')
    (b : Slot ctx b') (x : Slot ctx x') :
    Test ctx (fun v => x' v ∈ tier N (r' v) (O' v) (A' v) (b' v)) := by
  apply (Test.and (Test.mem x r) (Test.ex (Test.and (stepsTest W r.up b.up A.up Slot.new) (Test.someIn W b.up (meetsTest W O.up.up r.up.up Slot.new.up Slot.new x.up.up))))).iff_of
  intro v h
  rw [tier,Planting.span,mem_sep]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨e,_,eq,u⟩
    have s : e = steps N (r' v) (b' v) (A' v) := eq
    subst e
    exact u
  exact fun l => ⟨_,steps_mem W (r.2 _ h).2 (b.2 _ h).2 (A.2 _ h).2,rfl,l⟩

theorem tier_mono (W : Space N) (rm : r ∈ N) (o : Digits O) (s : a ⊆ b) :
    tier N r O A a ⊆ tier N r O A b := by
  intro x h
  unfold tier Planting.span at h ⊢
  obtain ⟨xr,y,ya,m⟩ := mem_sep.mp h
  have l := (meets_iff W o rm).mp m
  refine mem_sep.mpr ⟨xr,_,s ya,(meets_iff W o rm).mpr ⟨l.1,l.2.1,?_⟩⟩
  intro P k step
  refine l.2.2 P k ?_
  intro i hi j hj t e
  obtain ⟨_,_,c,cm,g,gm,f,z,za,v⟩ := rel_pair.mp e
  exact step _ hi _ hj t (rel_pair.mpr ⟨hi,hj,c,cm,g,gm,f,z,s za,v⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
