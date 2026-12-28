import IU13BNativeMSComplete

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}}

theorem ultra_tail {k U d : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (hd : M.mem d k) :
    ∃ Y, M.mem Y U ∧ ∀ a, M.mem a Y → ¬M.mem a d := by
  obtain ⟨R,hR⟩ := M.relate d U (M.env M.empty)
    (fun s => ∀ a, M.mem a (s 1) → a ≠ s 0) (by int16410)
  change M.Rel d U R (fun i X => ∀ a, M.mem a X → a ≠ i) at hR
  obtain ⟨f,hf,havoid⟩ := select hR (fun i hi => by
    have ik := hk.1 _ hd _ hi
    obtain ⟨S,hs⟩ := M.cut k (M.env i) (fun s => s 0 = s 1) (by int16410)
    change ∀ a, M.mem a S ↔ M.mem a k ∧ a = i at hs
    rcases hU.decide S (fun a ha => ((hs a).mp ha).1) with H | ⟨Y,hY,havoid⟩
    · obtain ⟨a,ha,hne⟩ := hU.free S H i
      exact (hne ((hs a).mp ha).2).elim
    · exact ⟨Y,hY,fun a ha e => havoid _ ha ((hs a).mpr ⟨e.symm ▸ ik,e⟩)⟩)
  obtain ⟨Y,hY,hV⟩ := hU.complete d f hd hf
  exact ⟨Y,hY,fun a ha ad => havoid a ad _ (hV _ ad _ ha) rfl⟩

end IU13B1.Large
