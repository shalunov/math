import IU13BNativeMSCompleteSmall

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem internal_natural_injection_cofinal {F : M.obj}
    (fm : M.Map F M.omega M.omega) (fi : M.InjOn F M.omega)
    {n : M.obj} (nw : M.mem n M.omega) :
    ∃ j, M.mem j M.omega ∧ M.mem n (M.app F j) := by
  classical
  by_contra no
  have h : ∀ j, M.mem j M.omega → M.mem (M.app F j) (M.succ n) := by
    intro j jw
    rcases M.omega_ord.2.2 _ _ (fm.2 _ jw).1 nw with eq | lt | gt
    · exact (M.mem_succ _ _).mpr (.inr eq)
    · exact (M.mem_succ _ _).mpr (.inl lt)
    · exact (no ⟨_,jw,gt⟩).elim
  exact smaller M.omega_card (M.laws.infinity.1.2 _ nw)
    ⟨F,⟨fm.1,fun j jw => ⟨h _ jw,(fm.2 _ jw).2⟩⟩,fi⟩

end IU13B1.Large
