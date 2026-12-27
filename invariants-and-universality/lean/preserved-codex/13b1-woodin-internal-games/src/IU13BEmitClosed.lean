import IU13BEmitStage

/-! The complement of the simultaneous graph is open in the five
binary coordinates and one coordinate in Baire space. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {e u v a b f n e' u' v' a' b' f' X Y : M.obj}

theorem stage_local (h : Stage M e u v a b f n)
    (se : same M n e e') (su : same M n u u') (sv : same M n v v')
    (sa : same M n a a') (sb : same M n b b')
    (q : ∀ i, M.mem i (M.succ n) → ∀ z, M.atPair f i z ↔ M.atPair f' i z) :
    Stage M e' u' v' a' b' f' n := by
  obtain ⟨⟨z,p,l⟩,ord,bits,cov⟩ := h
  have k (i) (hi : M.mem i n) := q i ((M.mem_succ _ _).mpr (.inl hi))
  refine ⟨⟨z,(q _ ((M.mem_succ _ _).mpr (.inr rfl)) _).mp p,l⟩,?_,?_,?_⟩
  · intro i j x y hi hj r s
    exact ord i j x y hi hj ((k _ hi _).mpr r) ((k _ hj _).mpr s)
  · intro i j hi hj r
    obtain ⟨x,y,w⟩ := bits i j hi hj ((k _ hi _).mpr r)
    exact ⟨(se _ hj).mp x,(sa _ hi).symm.trans (y.trans (su _ hj)),
      (sb _ hi).symm.trans (w.trans (sv _ hj))⟩
  · intro j hj m
    obtain ⟨i,hi,r⟩ := cov j hj ((se _ hj).mpr m)
    exact ⟨i,hi,(k _ hi _).mp r⟩

theorem agreed_edges (hn : M.mem n M.omega)
    (m : M.Map f M.omega X) (m' : M.Map f' M.omega Y) (t : extendsAt M n f f') :
    ∀ i, M.mem i n → ∀ z, M.atPair f i z ↔ M.atPair f' i z := by
  intro i hi z
  have mi := M.omega_ord.1 _ hn _ hi
  constructor
  · intro p
    rw [← map_at m p,t i hi]
    exact (m'.2 _ mi).2
  · intro p
    rw [← map_at m' p,← t i hi]
    exact (m.2 _ mi).2

theorem stage_congr (hn : M.mem n M.omega) (m : M.Map f M.omega X) (m' : M.Map f' M.omega Y)
    (se : same M n e e') (su : same M n u u') (sv : same M n v v')
    (sa : same M n a a') (sb : same M n b b') (t : extendsAt M (M.succ n) f f') :
    Stage M e u v a b f n ↔ Stage M e' u' v' a' b' f' n := by
  have q := agreed_edges (M.laws.infinity.1.2 _ hn) m m' t
  exact ⟨fun h => stage_local h se su sv sa sb q,fun h =>
    stage_local h (fun i l => (se i l).symm) (fun i l => (su i l).symm)
      (fun i l => (sv i l).symm) (fun i l => (sa i l).symm) (fun i l => (sb i l).symm)
      (fun i l z => (q i l z).symm)⟩

theorem emission_closed (he : real M e) (hu : real M u) (hv : real M v)
    (ha : real M a) (hb : real M b) (m : M.Map f M.omega M.omega)
    (bad : ¬(schedule M M.omega e f ∧ reads M M.omega f u a ∧ reads M M.omega f v b)) :
    ∃ n, M.mem n M.omega ∧ ∀ e' u' v' a' b' f',
      same M n e e' → same M n u u' → same M n v v' →
      same M n a a' → same M n b b' → extendsAt M (M.succ n) f f' →
      ¬(schedule M M.omega e' f' ∧ reads M M.omega f' u' a' ∧ reads M M.omega f' v' b') := by
  have fail : ∃ n, M.mem n M.omega ∧ ¬ Stage M e u v a b f n := by
    apply Classical.byContradiction
    intro no
    exact bad ((schedule_reads_iff he hu hv ha hb m).mpr
      (fun n hn => Classical.byContradiction fun h => no ⟨n,hn,h⟩))
  obtain ⟨k,hk,w⟩ := fail
  refine ⟨k,hk,?_⟩
  rintro _ _ _ _ _ _ se su sv sa sb t ⟨q,r,s⟩
  exact w ((stage_congr hk m q.1 se su sv sa sb t).mpr (stage_of q r s hk))

end IU13B.ModelBT.Wadge.Projective
