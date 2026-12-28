import IU13BNativeMSLegalRank
import IU13BNativeMSCofinalIndex

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem legal_cofinal_chain_meets_all {Q k J X Z G C D : M.obj}
    (jm : M.Map J M.omega M.omega) (ji : M.InjOn J M.omega)
    (gm : M.Map G M.omega X) (dm : M.Map D M.omega Z)
    (legal : ∀ i, M.mem i M.omega → ∀ j, M.mem j (M.succ (M.app J i)) →
      TowerSubTest M D j (M.app G i))
    (stage : ∀ i, M.mem i M.omega → M.sub (M.app C i) Q ∧
      M.Map (M.app G i) (M.app C i) k)
    (nested : ∀ j, M.mem j M.omega → ∀ i, M.mem i j → M.sub (M.app G i) (M.app G j))
    (cover : ∀ a, M.mem a Q → ∃ j, M.mem j M.omega ∧
      ∀ i, M.mem i M.omega → M.mem j (M.app J i) → M.mem a (M.app C i)) :
    ∃ A, M.Map A Q k ∧ ∀ j, M.mem j M.omega →
      ∃ a, M.mem a (M.app D j) ∧ M.sub a A := by
  have all a (aQ : M.mem a Q) : ∃ i, M.mem i M.omega ∧ M.mem a (M.app C i) := by
    obtain ⟨j,jw,h⟩ := cover _ aQ
    obtain ⟨i,iw,e⟩ := internal_natural_injection_cofinal jm ji jw
    exact ⟨_,iw,h _ iw e⟩
  obtain ⟨A,am,iA⟩ := internal_nested_assignment_union gm stage nested all
  refine ⟨A,am,fun j jw => ?_⟩
  obtain ⟨i,iw,e⟩ := internal_natural_injection_cofinal jm ji jw
  obtain ⟨V,a,dj,av,sub⟩ := legal _ iw _ ((M.mem_succ _ _).mpr (.inl e))
  exact ⟨a,(map_at dm dj).symm ▸ av,fun t ta => iA _ iw _ (sub _ ta)⟩

end IU13B1.Large
