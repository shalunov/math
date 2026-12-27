import IU11122RetainedRosters

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g E H K Z C I C₀ f h D U E' : V.obj}
variable {k z J W A π Q B ρ N O d α e R Y G M L T P x i n l : V.obj}

open IU11121.Forcing IU11121.Extension

variable {ord : Forcing.Order V.toSets} (pres : Presentation ord)
    {filterSet : Set V.obj} (gen : Generic ord filterSet)
local notation "𝓔" => extension pres gen
local notation "ι" => check pres gen

/-- Only the checked old sets and their checked functions are used.
The checked injection into the old omega witnesses countability. -/
theorem checked_index_data (res : IndexRestriction V k z C I C₀ f h) :
    (𝓔).AtMost (ι I) (𝓔).omega ∧ (𝓔).AtMost (ι C₀) (𝓔).omega ∧
    (𝓔).Map (ι f) (ι I) (ι C₀) ∧ (𝓔).Map (ι h) (ι C₀) (ι I) ∧
    (∀ i, (𝓔).mem (ι i) (ι I) ↔ V.mem i k ∧ V.mem (V.app z i) C) ∧
    (∀ i, V.mem i I → (𝓔).app (ι f) (ι i) = ι (V.app z i)) ∧
    (∀ y, V.mem y C₀ → (𝓔).app (ι h) (ι y) = ι (V.app h y)) ∧
    ∀ i, V.mem i I → (𝓔).app (ι h) (ι (V.app z i)) = ι i := by
  have bounded (A : V.obj) (small : V.AtMost A V.omega) :
      (𝓔).AtMost (ι A) (𝓔).omega := by
    obtain ⟨j,mj,inj⟩ := small
    exact ⟨ι j,check_map pres gen mj,checked_inj pres gen mj inj⟩
  refine ⟨bounded _ res.count,bounded _ res.code_count,
    check_map pres gen res.forward,check_map pres gen res.backward,
    fun i => (old_iff pres gen _ _).trans (res.values i),?_,
    fun _ my => check_app pres gen res.backward my,?_⟩
  · intro i mi
    rw [check_app pres gen res.forward mi,res.entry i mi]
  intro i mi
  rw [← res.entry i mi,check_app pres gen res.backward (res.forward.2 _ mi).1,res.left i mi]

/-- Membership only for the ground difference and patch, with graph
readback of the old family. This uses no measure on the extension. -/
theorem checked_retained_sets (dif : Diff V.toSets E H E')
    (rows : RetainedRosters V k S z W A N E' I C₀ h U D) :
    Diff (𝓔).toSets (ι E) (ι H) (ι E') ∧
    (∀ x, (𝓔).mem (ι x) (ι H) ↔ V.mem x H) ∧
    (∀ x, (𝓔).mem (ι x) (ι E') ↔ V.mem x E') ∧
    (𝓔).Map (ι D) (ι E') (ι U) ∧
    (∀ x, V.mem x E' → (𝓔).app (ι D) (ι x) = ι (V.app D x)) ∧
    (k ≠ V.empty → ∀ x, V.mem x E' → (𝓔).Map ((𝓔).app (ι D) (ι x)) (𝓔).omega (ι I)) := by
  refine ⟨?_,fun x => old_iff pres gen x H,fun x => old_iff pres gen x E',
    check_map pres gen rows.family,fun _ mx => check_app pres gen rows.family mx,?_⟩
  · intro t
    constructor
    · intro mt
      obtain ⟨x,mx,rfl⟩ := (old_members pres gen E' _).mp mt
      obtain ⟨ins,out⟩ := (dif x).mp mx
      exact ⟨(old_iff pres gen _ _).mpr ins,fun a => out ((old_iff pres gen _ _).mp a)⟩
    rintro ⟨mt,out⟩
    obtain ⟨x,mx,rfl⟩ := (old_members pres gen E _).mp mt
    exact (old_iff pres gen _ _).mpr ((dif x).mpr
      ⟨mx,fun a => out ((old_iff pres gen _ _).mpr a)⟩)
  intro ne x mx
  rw [check_app pres gen rows.family mx]
  exact check_map pres gen (rows.active ne x mx).1

end
end IU11122
