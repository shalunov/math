import SharpActualEMCrossFrontMin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- The original fixed parameters of a tuple are members of its
earlier marked carrier. -/
theorem SharpEMRealizationTest.cross_pair (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (ab : sharpEMReadPair V A W i n s t a b) : sharpEMCrossPair V W K n s t a b := by
  obtain ⟨_,ak,ik,_⟩ := sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
    (sharp_actual_em_order_last f.1.2)
  exact ⟨ab.1,ab.2.1,fun h hw => (ab.2.2 _ hw).imp_left fun e =>
    ⟨e.1,e.2.elim (fun eq => eq.symm ▸ ak) (ik _)⟩⟩

/-- Over a fixed front, agreement on ordinal parameters suffices for
every common parameter in the earlier marked cut. -/
theorem SharpEMRealizationTest.cross_front (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S) (front : SharpEMFront V Y W i j n s t) :
    sharpEMCrossFront V W K G.C T n s t ↔
      ∀ a b, sharpEMReadPair V A W i n s t a b → ∀ c, V.mem c G.C →
        (V.atPair T c a ↔ V.atPair T c b) := by
  refine ⟨fun good a b ab => good _ _ (q.cross_pair front.base f ab),?_⟩
  intro good
  obtain ⟨R,rel⟩ := V.relate W W (push A (push i (push n (push s (V.env t)))))
    (fun z => (z 0 = z 1 ∧ (z 0 = z 2 ∨ V.mem (z 0) (z 3))) ∨
      ∃ h, V.mem h (z 4) ∧ V.atPair (z 5) h (z 0) ∧ V.atPair (z 6) h (z 1)) (by int16410)
  have r : V.Rel W W R (sharpEMFrameVaries V A i n s t) := by
    refine ⟨rel.1,fun x y xw yw => (rel.2 _ _ xw yw).trans ?_⟩
    refine or_congr Iff.rfl ?_
    refine exists_congr fun h => and_congr_right fun hn => ?_
    exact ⟨fun e => ⟨map_at front.upper.1 e.1,map_at front.lower.1 e.2⟩,
      fun e => ⟨e.1 ▸ (front.upper.1.2 _ hn).2,e.2 ▸ (front.lower.1.2 _ hn).2⟩⟩
  have ready := (q.cross_carriers cut).1
  obtain ⟨N,h,inc,all⟩ := sharp_actual_em_cross_common G cut.2 cut.2 ready ready r
    (.inl ⟨rfl,.inl rfl⟩) (fun a b am bm pair => good a b ⟨am,bm,fun m mw =>
      (r.2 _ _ (am.2 _ mw).1 (bm.2 _ mw).1).mp (pair _ mw)⟩)
  have level := sharp_actual_em_order_last f.1.2
  have ik := (sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord front.base).2.1 level).2.2.1
  have kw := sharp_actual_em_cut_sub f cut (q.ord front.base).2.2.1
  have kn := h.levels _ _ f.1.1 (fun _ xi => inc _ (kw _ (ik _ xi)) (kw _ (ik _ xi))
    (.inl ⟨rfl,.inr xi⟩)) level
  rintro a b ⟨am,bm,pair⟩
  refine all _ _ am bm ?_
  intro m mw
  rcases pair _ mw with ⟨eq,xk⟩|slot
  · exact .inr ⟨eq,kn _ xk⟩
  · exact .inl ((r.2 _ _ (am.2 _ mw).1 (bm.2 _ mw).1).mpr (.inr slot))

theorem SharpEMFrontMin.cross_earlier (mn : SharpEMFrontMin G A Y W T j p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D F T)
    (f : sharpEMCutFrame V A i K O C E S) (front : SharpEMFront V Y W i l n s t)
    (lj : V.mem l j) : sharpEMCrossFront V W K G.C T n s t := by
  apply (q.cross_front G cut f front).mpr
  intro a b ab c cc
  exact Classical.byContradiction fun diff => mn.earlier l c front.top lj cc
    ⟨_,_,_,_,a,b,front,ab,diff⟩

end IU13B2.Dyadic.InternalTree.Loom
