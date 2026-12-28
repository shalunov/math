import IU13BNativeActualOrdinalPair

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B1.Skipped

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {π ℓ r z a : M.obj}

def RowWindow (M : ZFCModel.{0}) (π row n x a : M.obj) :=
  ∀ i k, M.mem i n → M.mem k n → Address M π row i k → (M.mem i x ↔ M.mem k a)

def InputWindow (M : ZFCModel.{0}) (π n ℓ r z a : M.obj) :=
  RowWindow M π M.empty n ℓ a ∧ RowWindow M π M.one n r a ∧ RowWindow M π M.two n z a

theorem inputWindow_of_inputs (gm : Grid M π) (h : Inputs M π ℓ r z a)
    {n l₀ r₀ z₀ a₀ : M.obj} (hn : M.mem n M.omega)
    (lb : BitsAt M ℓ n l₀) (rb : BitsAt M r n r₀) (zb : BitsAt M z n z₀) (ab : BitsAt M a n a₀) :
    InputWindow M π n l₀ r₀ z₀ a₀ := by
  refine ⟨?_,?_,?_⟩
  · intro i k hi hk address
    exact (lb.2 _ hi).trans ((h _ (M.omega_ord.1 _ hn _ hi)).1.trans
      ((read_grid gm address).trans (ab.2 _ hk).symm))
  · intro i k hi hk address
    exact (rb.2 _ hi).trans ((h _ (M.omega_ord.1 _ hn _ hi)).2.1.trans
      ((read_grid gm address).trans (ab.2 _ hk).symm))
  · intro i k hi hk address
    exact (zb.2 _ hi).trans ((h _ (M.omega_ord.1 _ hn _ hi)).2.2.trans
      ((read_grid gm address).trans (ab.2 _ hk).symm))

private theorem fit (i k : M.obj) (iw : M.mem i M.omega) (kw : M.mem k M.omega) :
    ∃ n, M.mem n M.omega ∧ M.mem i n ∧ M.mem k n := by
  rcases M.omega_ord.2.2 _ _ iw kw with e|e|e
  · exact ⟨M.succ i,M.laws.infinity.1.2 _ iw,(M.mem_succ _ _).mpr (.inr rfl),
      (M.mem_succ _ _).mpr (.inr e.symm)⟩
  · exact ⟨M.succ k,M.laws.infinity.1.2 _ kw,(M.mem_succ _ _).mpr (.inl e),
      (M.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨M.succ i,M.laws.infinity.1.2 _ iw,(M.mem_succ _ _).mpr (.inr rfl),
      (M.mem_succ _ _).mpr (.inl e)⟩

theorem inputs_of_all_windows (gm : Grid M π)
    (h : ∀ n, M.mem n M.omega → ∃ l₀ r₀ z₀ a₀, BitsAt M ℓ n l₀ ∧
      BitsAt M r n r₀ ∧ BitsAt M z n z₀ ∧ BitsAt M a n a₀ ∧ InputWindow M π n l₀ r₀ z₀ a₀) :
    Inputs M π ℓ r z a := by
  intro i hi
  have aRow (row x : M.obj) (rw : M.mem row M.omega)
      (take : ∀ n l₀ r₀ z₀ a₀, BitsAt M ℓ n l₀ → BitsAt M r n r₀ → BitsAt M z n z₀ →
        InputWindow M π n l₀ r₀ z₀ a₀ → ∃ u, BitsAt M x n u ∧ RowWindow M π row n u a₀) :
      M.mem i x ↔ Bit M π a row i := by
    obtain ⟨k,kw,ad⟩ := gm.total rw hi
    obtain ⟨n,nw,in₀,kn⟩ := fit i k hi kw
    obtain ⟨l₀,r₀,z₀,a₀,lb,rb,zb,ab,w⟩ := h _ nw
    obtain ⟨u,ub,g⟩ := take _ _ _ _ _ lb rb zb w
    exact (ub.2 _ in₀).symm.trans ((g _ _ in₀ kn ad).trans
      ((ab.2 _ kn).trans (read_grid gm ad).symm))
  have e := M.laws.infinity.1.1
  have o := M.laws.infinity.1.2 _ e
  have t := M.laws.infinity.1.2 _ o
  exact ⟨aRow _ _ e (fun _ l₀ _ _ _ lb _ _ w => ⟨l₀,lb,w.1⟩),
    aRow _ _ o (fun _ _ r₀ _ _ _ rb _ w => ⟨r₀,rb,w.2.1⟩),
    aRow _ _ t (fun _ _ _ z₀ _ _ _ zb w => ⟨z₀,zb,w.2.2⟩)⟩

end IU13B1.NativeProjection
