import IU1772WalkMarksStand
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem inc_mem (W : Space N) (m : Z ∈ N) : insert Z Z ∈ N := by
  have e : insert Z Z = ({Z} : ZFSet.{u}) ∪ Z := by
    ext x
    simp only [mem_insert_iff,mem_union,mem_singleton]
  rw [e]
  exact W.union (singleton_mem W m) m

def incTest {α : Type (u+1)} {ctx : Env N α} {d l : α → ZFSet.{u}} (W : Space N)
    (hz : Slot ctx d) (hk : Slot ctx l) :
    Test ctx (fun q => l q = insert (d q) (d q)) := by
  apply ((Test.mem hz hk).and ((Test.every W hz (Test.mem Slot.new hk.up)).and
    (Test.every W hk ((Test.eq Slot.new hz.up).or (Test.mem Slot.new hz.up))))).iff_of
  intro q _
  constructor
  · rintro ⟨u,v,c⟩
    exact ZFSet.ext fun x =>
      ⟨fun k => mem_insert_iff.mpr (c x k),fun k => (mem_insert_iff.mp k).elim
        (fun e => e.symm ▸ u) (v x)⟩
  intro e
  dsimp only
  rw [e]
  exact ⟨mem_insert _ _,fun _ h => mem_insert_of_mem _ h,fun _ => mem_insert_iff.mp⟩

def Ribbon (I C F H S v b w c : ZFSet.{u}) :=
  pairSep (fun i p => ∃ Z ∈ S, pair i Z ∈ F ∧ Stand H S (insert Z Z) v b w c p) I C

theorem ribbon_mem (W : Space N) (im : I ∈ N) (cm : C ∈ N) (fm : F ∈ N)
    (hm : H ∈ N) (sm : S ∈ N) (vm : v ∈ N) (bm : b ∈ N) (wm : w ∈ N) (km : c ∈ N) :
    Ribbon I C F H S v b w c ∈ N := by
  have u := (((((two wm km).cons bm).cons vm).cons sm).cons hm).cons fm
  refine relation W im cm u _ ?_
  apply (Test.someIn W (parameter u 2).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter u 0).up.up.up).and
      (((incTest W Slot.new.up Slot.new).and
       (standTest W (parameter u 1).up.up.up.up (parameter u 2).up.up.up.up Slot.new
        (parameter u 3).up.up.up.up (parameter u 4).up.up.up.up (parameter u 5).up.up.up.up
        (parameter u 6).up.up.up.up Slot.new.up.up)).ex))).iff_of
  intro q _
  constructor
  · rintro ⟨z,l,k,y,_,e,r⟩
    dsimp only at e r
    subst y
    exact ⟨z,l,k,r⟩
  exact fun ⟨z,l,k,r⟩ => ⟨z,l,k,_,inc_mem W (W.down sm l),rfl,r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
