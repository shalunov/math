import IU1772EventsBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def Large (N k r B i b : ZFSet.{u}) :=
  Infinite N b ∧ Sub k b ∧ pair i b ∈ B ∧ ∀ c ∈ r, pair i c ∈ B → c = b

def Permit (N r k s m z : ZFSet.{u}) :=
  ∃ i ∈ N, ∃ A ∈ N, ∃ B ∈ N, s = state i A B ∧
    ((EmptySet m ∧ ∃ j ∈ N, pair i j ∈ A ∧ z = state j A B) ∨
     ∃ b ∈ r, Large N k r B i b ∧ m ∈ b)

variable {α : Type (u+1)} {ctx : Env N α} {r' k' i' A' B' b' s' m' z' : α → ZFSet.{u}}

def stateTest (W : Space N) (i : Slot ctx i') (A : Slot ctx A') (B : Slot ctx B')
    (s : Slot ctx s') : Test ctx (fun v => s' v = state (i' v) (A' v) (B' v)) := by
  apply (Test.ex (Test.and (Test.pairIs W A.up B.up Slot.new) (Test.pairIs W i.up Slot.new s.up))).iff_of
  intro v h
  exact ⟨fun ⟨_,_,e,p⟩ => by rw [state,← e]; exact p,
    fun e => ⟨_,W.pairing (A.2 _ h).2 (B.2 _ h).2,rfl,e⟩⟩

def largeTest (W : Space N) (k : Slot ctx k') (r : Slot ctx r') (B : Slot ctx B')
    (i : Slot ctx i') (b : Slot ctx b') : Test ctx (fun v => Large N (k' v) (r' v) (B' v) (i' v) (b' v)) :=
  (Test.and (Test.Infinite W b) (Test.and (Test.Sub W k b) (Test.and (Test.edge W i b B) (Test.every W r (Test.imp (Test.edge W i.up Slot.new B.up) (Test.eq Slot.new b.up))))))

def permitTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (s : Slot ctx s')
    (m : Slot ctx m') (z : Slot ctx z') :
    Test ctx (fun v => Permit N (r' v) (k' v) (s' v) (m' v) (z' v)) :=
  (Test.ex (Test.ex (Test.ex (Test.and (stateTest W Slot.new.up.up Slot.new.up Slot.new s.up.up.up) (Test.or (Test.and (Test.EmptySet W m.up.up.up) (Test.ex (Test.and (Test.edge W Slot.new.up.up.up Slot.new Slot.new.up.up) (stateTest W Slot.new Slot.new.up.up Slot.new.up z.up.up.up.up)))) (Test.someIn W r.up.up.up (Test.and (largeTest W k.up.up.up.up r.up.up.up.up Slot.new.up Slot.new.up.up.up Slot.new) (Test.mem m.up.up.up.up Slot.new))))))))

theorem permit_read (h : Permit N r k (state i A B) m z) :
    (m = ∅ ∧ ∃ j ∈ N, pair i j ∈ A ∧ z = state j A B) ∨
    ∃ b ∈ r, Large N k r B i b ∧ m ∈ b := by
  obtain ⟨_,_,_,_,_,_,e,h⟩ := h
  obtain ⟨rfl,t⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  exact h.imp_left fun v => ⟨zero_unique v.1,v.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
