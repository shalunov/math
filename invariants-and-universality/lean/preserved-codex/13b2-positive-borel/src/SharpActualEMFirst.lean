import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Y W i n s t j : V.obj}

/-- Change the zeroth entry to j. The new tuple and the original upper
tuple are both later than j in the sense allowing equality there. -/
theorem sharp_actual_em_first
    (ord : ∀ x, V.mem x Y → V.Ordinal x) (iy : V.mem i Y) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun u => V.mem u Y) i n s)
    (lt : sharpEMFrameLater V W (fun u => V.mem u Y) i n t)
    (zn : V.mem V.empty n) (first : V.app t V.empty = i)
    (other : ∀ h, V.mem h n → h ≠ V.empty → V.app s h = V.app t h)
    (jy : V.mem j Y) (jw : V.mem j W) (ij : V.mem i j) (js : V.mem j (V.app s V.empty)) :
    ∃ u, sharpEMFrameLater V W (fun z => V.mem z Y) i n u ∧ V.app u V.empty = j ∧
      (∀ h, V.mem h n → h ≠ V.empty → V.app u h = V.app t h) ∧
      sharpEMFrameLater V W (fun z => V.mem z Y) j n u ∧
      sharpEMFrameLater V W (fun z => V.mem z Y) j n s := by
  have ni : ¬ V.mem j i := fun ji => IU16410.not_self V _ ((ord _ iy).1 _ ji _ ij)
  have high (h) (hn : V.mem h n) (zh : V.mem V.empty h) : V.mem j (V.app s h) :=
    (ord _ (ls.2.1 _ hn).1).1 _ (ls.2.2 _ _ zn hn zh) _ js
  have later : sharpEMFrameLater V W (fun z => V.mem z Y) j n s := by
    refine ⟨ls.1,fun h hn => ⟨(ls.2.1 _ hn).1,?_⟩,ls.2.2⟩
    have lower : V.mem j (V.app s h) := by
      rcases (ord_mem V.omega_ord nw).2.2 _ _ zn hn with eq|zh|hz
      · exact eq ▸ js
      · exact high _ hn zh
      · exact (V.laws.empty_spec _ hz).elim
    exact fun hj => IU16410.not_self V _ ((ord _ jy).1 _ hj _ lower)
  obtain ⟨F,_,_,_,rows⟩ := sharp_actual_em_replace_at lt.1 zn (X := W) (fun _ h => h)
  have rt := rows j jw
  have rs : sharpEMReplaces V W n V.empty s j (V.app F j) :=
    ⟨rt.1,rt.2.1,fun h hn ne => (rt.2.2 _ hn ne).trans (other _ hn ne).symm⟩
  have low (h) (_ : V.mem h n) (hz : V.mem h V.empty) : V.mem (V.app s h) j :=
    (V.laws.empty_spec h hz).elim
  have mt (h) (hn : V.mem h n) (zh : V.mem V.empty h) : V.mem j (V.app t h) := by
    have ne : h ≠ V.empty := fun e => IU16410.not_self V _ (e ▸ zh)
    rw [← other _ hn ne]
    exact high _ hn zh
  have lo (h) (hn : V.mem h n) (hz : V.mem h V.empty) : V.mem (V.app t h) j :=
    (ord _ jy).1 _ ij _ (first ▸ lt.2.2 _ _ hn zn hz)
  exact ⟨_,rt.later lt jy ni lo mt,rt.2.1,rt.2.2,
    rs.later later jy (IU16410.not_self V _) low high,later⟩

theorem sharp_actual_em_range_widen {A u : V.obj}
    (ord : ∀ x, V.mem x Y → V.Ordinal x) (jy : V.mem j Y) (ij : V.mem i j) :
    ∀ x y, sharpEMFrameVaries V A i n u s x y → sharpEMFrameVaries V A j n u s x y := by
  rintro x y (⟨e,fx⟩|move)
  · exact .inl ⟨e,fx.imp_right ((ord j jy).1 _ ij _)⟩
  · exact .inr move

end IU13B2.Dyadic.InternalTree.Loom
