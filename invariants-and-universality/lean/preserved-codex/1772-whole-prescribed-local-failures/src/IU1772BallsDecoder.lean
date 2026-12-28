import IU1772BallsStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Compare (H x y : ZFSet.{u}) :=
  Field x fun p q => Field y fun s t =>
    x ≠ y ∧ pair p t ∈ H ∧ pair s q ∈ H

def decode (A H : ZFSet.{u}) :=
  pairSep (Compare H) (prod A A) (prod A A)

variable {α : Type (u+1)} {ctx : Env N α} {h' x' y' : α → ZFSet.{u}}

def compareTest (W : Space N) (H : Slot ctx h') (X : Slot ctx x') (Y : Slot ctx y') :
    Test ctx (fun v => Compare (h' v) (x' v) (y' v)) := by
  have tr : Transitive N := fun _ k _ w => W.down k w
  refine fieldTest tr X (fun i p q => Field (y' i) fun s t =>
    x' i ≠ y' i ∧ pair p t ∈ h' i ∧ pair s q ∈ h' i) ?_
  refine fieldTest tr Y.up.up (fun (i : ZFSet.{u} × ZFSet.{u} × α) s t =>
    x' i.2.2 ≠ y' i.2.2 ∧ pair i.2.1 t ∈ h' i.2.2 ∧ pair s i.1 ∈ h' i.2.2) ?_
  exact ((Test.eq X.up.up.up.up Y.up.up.up.up).not.and
    ((Test.edge W Slot.new.up.up.up Slot.new H.up.up.up.up).and
      (Test.edge W Slot.new.up Slot.new.up.up H.up.up.up.up)))

theorem decode_mem (W : Space N) (am : A ∈ N) (hm : H ∈ N) :
    decode A H ∈ N := by
  have v := two hm am
  exact relation W (W.prod am am) (W.prod am am) v _
    (compareTest W (parameter v 0).up.up Slot.new.up Slot.new)

theorem decode_pair : pair (pair p q) (pair s t) ∈ decode A H ↔
    (p ∈ A ∧ q ∈ A) ∧ (s ∈ A ∧ t ∈ A) ∧
    pair p q ≠ pair s t ∧ pair p t ∈ H ∧ pair s q ∈ H := by
  simp only [decode,Compare,rel_pair,pair_mem_prod,field_pair]

theorem decode_simple : Simple (prod A A) (decode A H) := by
  refine ⟨fun _ h => mem_prod.mp (rel_sub h),?_⟩
  intro x h
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp h
  refine ⟨fun k => (decode_pair.mp k).2.2.1 rfl,?_⟩
  intro y w
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_prod.mp w
  rw [decode_pair,decode_pair]
  exact ⟨fun ⟨u,v,e,a,b⟩ => ⟨v,u,Ne.symm e,b,a⟩,fun ⟨u,v,e,a,b⟩ => ⟨v,u,Ne.symm e,b,a⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Balls
end
