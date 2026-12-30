import SharpActualEMNonOrdinalCopy
import SharpActualEMTupleAtoms
import SharpActualEMTupleGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A v W Q D F T γ i n s t a b m x : V.obj}
  {P : V.obj → Prop}

/-- Transport a trial value on the entire internal prefix. A named value
follows its tuple coordinate. An unnamed ordinal is placed in the matching
gap, while any other fresh value is copied by its incoming memberships. -/
theorem sharp_actual_em_tuple_trial (f : sharpEMCutFrame V A v W Q D F T)
    (lv : ¬ ∃ z, V.mem z v ∧ v = V.succ z) (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ z, P z → V.Ordinal z ∧ V.mem γ z ∧ V.mem z v ∧
      ¬ ∃ q, V.mem q z ∧ z = V.succ q)
    (pi : P i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W P i n s) (lt : sharpEMFrameLater V W P i n t)
    (am : V.Map a V.omega W) (bm : V.Map b V.omega W)
    (mv : ∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h))
    (mw : V.mem m V.omega) (xw : V.mem x W) :
    ∃ y, V.mem y W ∧ (V.mem x A ↔ V.mem y A) ∧ ∀ h, V.mem h m →
      (x = V.app a h ↔ y = V.app b h) ∧
      (V.mem x (V.app a h) ↔ V.mem y (V.app b h)) ∧
      (V.mem (V.app a h) x ↔ V.mem (V.app b h) y) := by
  have high (z : V.obj) (pz : P z) := And.intro (ord _ pz).1 (ord _ pz).2.1
  have on := ord_mem V.omega_ord nw
  have cmp {u v z w : V.obj} (h : sharpEMFrameVaries V A i n s t u v)
      (l : sharpEMFrameVaries V A i n s t z w) :=
    sharp_actual_em_tuple_pair og ag high pi on.2.2 ls lt h l
  have sub := V.omega_ord.1 _ mw
  by_cases named : ∃ y, V.mem y W ∧ sharpEMFrameVaries V A i n s t x y
  · obtain ⟨y,yw,xy⟩ := named
    have mark : sharpEMFrameVaries V A i n s t A A := .inl ⟨rfl,.inl rfl⟩
    refine ⟨y,yw,(cmp xy mark).2,fun h hm => ?_⟩
    have slot := mv _ (sub _ hm)
    exact ⟨(cmp xy slot).1,(cmp xy slot).2,(cmp slot xy).2⟩
  have notFixed : ¬ (x = A ∨ V.mem x i) := fun fx => named ⟨x,xw,.inl ⟨rfl,fx⟩⟩
  have nx : ¬ V.mem x i := fun xi => notFixed (.inr xi)
  have fresh (k : V.obj) (kn : V.mem k n) : x ≠ V.app s k :=
    fun e => named ⟨_,(lt.1.2 _ kn).1,.inr ⟨k,kn,e.symm,rfl⟩⟩
  obtain ⟨oi,gi,iv,li⟩ := ord _ pi
  have xa : ¬ V.mem x A := fun h => nx (oi.1 _ gi _ (ag _ h))
  have ov := f.1.1
  obtain ⟨_,aw,vw,seg⟩ := sharp_actual_em_history_mark ag ov (ov.1 _ iv _ gi)
    (sharp_actual_em_order_last f.1.2)
  by_cases ox : V.Ordinal x
  · have xv := (seg _ ox).mp xw
    have ix : V.sub i x := by
      rcases ov.2.2 _ _ iv xv with e|lt|gt
      · exact e.symm ▸ (show V.sub x x from fun _ h => h)
      · exact ox.1 _ lt
      · exact (nx gt).elim
    obtain ⟨c,ci,gc,bound⟩ := sharp_actual_em_fixed_bound oi li gi am mw
    obtain ⟨y,yv,cy,gap⟩ := sharp_actual_em_tuple_gap_any ov lv
      (P := P) (fun z pz => ⟨(ord _ pz).1,(ord _ pz).2.2⟩) pi ci nw ls lt xv fresh
    have oy := ord_mem ov yv
    have gy := oy.1 _ cy _ gc
    have ya : ¬ V.mem y A := fun h => IU16410.not_self V _ (og.1 _ (ag _ h) _ gy)
    refine ⟨y,vw _ yv,iff_of_false xa ya,fun h hm => ?_⟩
    rcases mv _ (sub _ hm) with ⟨eq,fix⟩|⟨k,kn,ka,kb⟩
    · rw [← eq]
      rcases fix with e|hi
      · rw [e]
        have ne : y ≠ A := fun e => IU16410.not_self V _ (ag _ (e ▸ gy))
        exact ⟨iff_of_false (fun e => notFixed (.inl e)) ne,iff_of_false xa ya,
          sharp_actual_em_frame_mark_member og ag ox (ix _ gi) oy gy⟩
      have hx := ix _ hi
      have hy := oy.1 _ cy _ (bound _ hm hi)
      have apart {z : V.obj} (oz : V.Ordinal z) (hz : V.mem (V.app a h) z) :
          z ≠ V.app a h ∧ ¬ V.mem z (V.app a h) :=
        ⟨fun e => IU16410.not_self V _ (e ▸ hz),
          fun zh => IU16410.not_self V _ (oz.1 _ hz _ zh)⟩
      exact ⟨iff_of_false (apart ox hx).1 (apart oy hy).1,
        iff_of_false (apart ox hx).2 (apart oy hy).2,iff_of_true hx hy⟩
    · rw [← ka,← kb]
      exact ⟨iff_of_false (fresh _ kn) (gap _ kn).1,(gap _ kn).2⟩
  · have same (h l : V.obj) (hw : V.mem h V.omega) (lw : V.mem l V.omega) :=
      (cmp (mv _ hw) (mv _ lw)).1
    obtain ⟨y,yw,ya,copy⟩ := sharp_actual_em_nonordinal_copy f lv aw am bm same mw x
    refine ⟨y,yw,iff_of_false xa ya,fun h hm => ?_⟩
    obtain ⟨ne,ny,eq⟩ := copy _ hm
    have apart : x ≠ V.app a h ∧ ¬ V.mem x (V.app a h) := by
      have alt : V.app a h = A ∨ V.Ordinal (V.app a h) := by
        rcases mv _ (sub _ hm) with ⟨_,e|hi⟩|⟨k,kn,ka,_⟩
        · exact .inl e
        · exact .inr (ord_mem oi hi)
        · exact .inr (ka ▸ (ord _ (ls.2.1 _ kn).1).1)
      rcases alt with e|oh
      · rw [e]
        exact ⟨fun e => notFixed (.inl e),xa⟩
      exact ⟨fun e => ox (e.symm ▸ oh),fun h => ox (ord_mem oh h)⟩
    exact ⟨iff_of_false apart.1 ne,iff_of_false apart.2 ny,eq⟩

end IU13B2.Dyadic.InternalTree.Loom
