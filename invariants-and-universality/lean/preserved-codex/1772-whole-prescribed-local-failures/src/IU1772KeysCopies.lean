import IU1772KeysIndex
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

def copy (b x s i : ZFSet.{u}) := pair b (pair (pair x s) i)

def Qualified (N r k Δ T X b p : ZFSet.{u}) :=
  ∃ x ∈ X, ∃ s ∈ N, ∃ i ∈ b, p = pair (pair x s) i ∧
    (∃ v ∈ r, Info N x b v) ∧ ∃ c ∈ r, CutAt N r k Δ T b c ∧ s ∈ stock N X b c

def copies (N r k Δ T X Y : ZFSet.{u}) :=
  pairSep (Qualified N r k Δ T X) (bands N r k) (prod (prod X Y) r)

theorem copy_eq : copy b x s i = copy a y z j ↔ b = a ∧ x = y ∧ s = z ∧ i = j := by
  simp only [copy,pair_inj,and_assoc]

theorem copy_data (h : copy b x s i ∈ copies N r k Δ T X Y) :
    b ∈ bands N r k ∧ x ∈ X ∧ s ∈ Y ∧ i ∈ b ∧ (∃ v ∈ r, Info N x b v) ∧
      ∃ c ∈ r, CutAt N r k Δ T b c ∧ s ∈ stock N X b c := by
  obtain ⟨w,z,_,hx,_,_,_,ib,p,t⟩ := rel_pair.mp h
  obtain ⟨eq,rfl⟩ := pair_inj.mp p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨w,hx,(pair_mem_prod.mp (pair_mem_prod.mp z).1).2,ib,t⟩

theorem copy_view (h : u ∈ copies N r k Δ T X Y) :
    ∃ b x s i, u = copy b x s i := by
  obtain ⟨b,_,_,_,rfl,x,_,s,_,i,_,rfl,_⟩ := mem_pairSep.mp h
  exact ⟨_,_,_,_,rfl⟩

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' : α → ZFSet.{u}}

def copyTest (W : Space N) (b : Slot ctx b') (x : Slot ctx x') (s : Slot ctx s')
    (i : Slot ctx i') (u : Slot ctx u') :
    Test ctx (fun v => u' v = copy (b' v) (x' v) (s' v) (i' v)) := by
  apply (Test.ex (Test.and (Test.pairIs W x.up s.up Slot.new) (stateTest W b.up Slot.new i.up u.up))).iff_of
  intro v h
  exact ⟨fun ⟨_,_,e,j⟩ => by rw [copy,← e]; exact j,fun e =>
    ⟨_,W.pairing (x.2 _ h).2 (s.2 _ h).2,rfl,e⟩⟩

def qualTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (D : Slot ctx D') (T : Slot ctx T')
    (X : Slot ctx X') (b : Slot ctx b') (p : Slot ctx p') :
    Test ctx (fun w => Qualified N (r' w) (k' w) (D' w) (T' w) (X' w) (b' w) (p' w)) := by
  apply (Test.someIn W X (Test.ex (Test.someIn W b.up.up (Test.and (Test.ex (Test.and (Test.pairIs W Slot.new.up.up.up Slot.new.up.up Slot.new) (Test.pairIs W Slot.new Slot.new.up p.up.up.up.up))) (Test.and (Test.someIn W r.up.up.up (infoTest W Slot.new.up.up.up b.up.up.up.up Slot.new)) (Test.someIn W r.up.up.up (Test.and (cutTest W r.up.up.up.up k.up.up.up.up D.up.up.up.up T.up.up.up.up b.up.up.up.up Slot.new) (stockTest W X.up.up.up.up b.up.up.up.up Slot.new Slot.new.up.up)))))))).iff_of
  intro w hw
  constructor
  · rintro ⟨x,h,s,m,i,l,⟨z,_,e,g⟩,u⟩
    exact ⟨_,h,_,m,_,l,by rw [← show z = pair x s from e]; exact g,u⟩
  rintro ⟨x,h,s,m,i,l,e,u⟩
  exact ⟨_,h,_,m,_,l,⟨_,W.pairing (W.down (X.2 _ hw).2 h) m,rfl,e⟩,u⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
end
