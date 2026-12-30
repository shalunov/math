import SharpActualEMRegisterRun
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {N M U Fix Codes Words C Dom Eval Default Result
  Codes' Words' Dom' Eval' Result' B : V.obj}

/-- Restricting the tape may change its graphs, the number of registers,
and the selector representation. Only the reads on the common inputs count. -/
theorem sharp_actual_em_register_prefix
    (run : SharpEMRegisterRun V N U Fix Codes Words Dom Eval Default Result)
    (next : SharpEMRegisterRun V M U Fix Codes' Words' Dom' Eval' Default Result')
    (ob : V.Ordinal B) (bn : V.sub B N) (bm : V.sub B M)
    (cc : ∀ i, V.mem i B → V.mem (V.app Codes i) C ∧ V.app Codes i = V.app Codes' i)
    (ww : ∀ i, V.mem i B → V.app Words i = V.app Words' i)
    (legal : ∀ i, V.mem i B → ∃ K, sharpTermTaggedWord V K i Fix ∧ V.Map (V.app Words i) V.omega K)
    (em : V.Map Eval Dom U) (em' : V.Map Eval' Dom' U)
    (agreement : ∀ c a, V.mem c C → V.Map a V.omega U →
      let k := V.ordered c a
      (V.mem k Dom ↔ V.mem k Dom') ∧ (V.mem k Dom → V.app Eval k = V.app Eval' k)) :
    ∀ i, V.mem i B → V.app Result i = V.app Result' i := by
  obtain ⟨D,d⟩ := V.cut B (push Result (V.env Result'))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ ¬ x = y) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i B ∧
    ∃ x y, V.atPair Result i x ∧ V.atPair Result' i y ∧ ¬ x = y at d
  have bad (i : V.obj) (ib : V.mem i B) (ne : V.app Result i ≠ V.app Result' i) : V.mem i D :=
    (d _).mpr ⟨ib,_,_,(run.map.2 _ (bn _ ib)).2,(next.map.2 _ (bm _ ib)).2,ne⟩
  intro u ub
  apply Classical.byContradiction
  intro neq
  obtain ⟨i,id',mi⟩ := V.laws.foundation D (nonempty_set (bad u ub neq))
  obtain ⟨ib,x,y,ix,iy,ne⟩ := (d _).mp id'
  have past (j : V.obj) (ji : V.mem j i) : V.app Result j = V.app Result' j :=
    Classical.byContradiction fun no => mi _ ji (bad j (ob.1 _ ib _ ji) no)
  obtain ⟨a,am,mov,fixed,value⟩ := run.step i (bn _ ib)
  obtain ⟨a',am',mov',fixed',value'⟩ := next.step i (bm _ ib)
  obtain ⟨K,key,wm⟩ := legal i ib
  rw [← ww i ib] at mov' fixed'
  have same (n : V.obj) (nn : V.mem n V.omega) : V.app a n = V.app a' n := by
    obtain ⟨tk,wt⟩ := wm.2 n nn
    rcases (key _).mp tk with ⟨j,ji,e⟩|⟨z,zf,e⟩
    · exact (mov _ _ nn ji (e ▸ wt)).trans ((past _ ji).trans (mov' _ _ nn ji (e ▸ wt)).symm)
    · exact (fixed _ _ nn zf (e ▸ wt)).trans (fixed' _ _ nn zf (e ▸ wt)).symm
  have eq : a = a' := by
    apply V.laws.ext
    intro p
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨n,nn,rfl⟩ := am.1 p h
      rw [same n nn]
      exact (am'.2 _ nn).2
    · obtain ⟨n,nn,rfl⟩ := am'.1 p h
      rw [← same n nn]
      exact (am.2 _ nn).2
  subst a'
  obtain ⟨ci,ec⟩ := cc i ib
  rw [← ec] at value'
  obtain ⟨dom,app⟩ := agreement _ a ci am
  apply ne
  rw [← map_at run.map ix,← map_at next.map iy]
  rcases value with ⟨md,edge⟩|⟨no,e⟩ <;> rcases value' with ⟨md',edge'⟩|⟨no',e'⟩
  · exact (map_at em edge).symm.trans ((app md).trans (map_at em' edge'))
  · exact (no' (dom.mp md)).elim
  · exact (no (dom.mpr md')).elim
  · exact e.trans e'.symm

end IU13B2.Dyadic.InternalTree.Loom
