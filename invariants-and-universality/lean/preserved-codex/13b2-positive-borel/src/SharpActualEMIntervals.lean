import SharpActualEMSilverJoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I J P H : V.obj → Prop} {β : V.obj}

/-- Shrinking the moving class preserves every receiver field as soon as the
new class has all internal block lengths. Its cutoff remains exactly β. -/
theorem sharp_actual_em_thin_tail (tail : forcingTail V I J P β)
    (sub : ∀ i, H i → J i) (blocks : longBlocks V H) :
    forcingTail V I H P β := by
  refine ⟨fun i h => tail.ord _ (sub _ h),blocks,?_,fun i h => tail.cuts _ (sub _ h)⟩
  intro i hi n s t l r
  exact tail.good _ (sub _ hi) n s t
    ⟨fun a => ⟨sub _ (l.1 a).1,(l.1 a).2⟩,l.2⟩
    ⟨fun a => ⟨sub _ (r.1 a).1,(r.1 a).2⟩,r.2⟩

/-- The endpoint is not needed as a block member. This permits disjoint
intervals with space reserved below each block, even for a nonstandard r. -/
def sharpEMInterval (V : ZFCModel.{0}) (J : V.obj → Prop) (r h t : V.obj) : Prop :=
  V.Ordinal t ∧ V.mem h t ∧ ∃ F X, V.Map F r X ∧
    (∀ i, V.mem i r → J (V.app F i) ∧ V.mem h (V.app F i) ∧ V.mem (V.app F i) t) ∧
    ∀ i j, V.mem i r → V.mem j r → V.mem i j → V.mem (V.app F i) (V.app F j)

theorem sharp_actual_em_interval (ord : ∀ i, J i → V.Ordinal i) (blocks : longBlocks V J)
    {r h : V.obj} (orr : V.Ordinal r) (oh : V.Ordinal h) :
    ∃ t, sharpEMInterval V J r h t := by
  obtain ⟨F,X,fm,pts,inc⟩ := blocks (V.succ r) h (sharp_em_succ_ordinal orr) oh
  have last : V.mem r (V.succ r) := (V.mem_succ _ _).mpr (.inr rfl)
  have lift : V.sub r (V.succ r) := fun _ hi => (V.mem_succ _ _).mpr (.inl hi)
  obtain ⟨g,gm,agree⟩ := sharp_restrict_assignment fm lift
  have eq (i : V.obj) (ir : V.mem i r) : V.app g i = V.app F i :=
    map_at gm ((agree i _ ir).mp (fm.2 _ (lift _ ir)).2)
  obtain ⟨jt,ht⟩ := pts _ last
  refine ⟨_,ord _ jt,ht,g,X,gm,?_,?_⟩
  · intro i ir
    rw [eq _ ir]
    obtain ⟨ji,hi⟩ := pts _ (lift _ ir)
    exact ⟨ji,hi,inc _ _ (lift _ ir) last ir⟩
  intro i j ir jr ij
  rw [eq _ ir,eq _ jr]
  exact inc _ _ (lift _ ir) (lift _ jr) ij

/-- Cofinal starts suffice for all internally indexed lengths. A family of
external points alone would not suffice for this conclusion. -/
theorem sharp_actual_em_interval_blocks (ord : ∀ i, J i → V.Ordinal i)
    {R : V.obj → Prop} {h t : V.obj → V.obj}
    (cof : ∀ k, V.Ordinal k → ∃ r, R r ∧ V.mem k r)
    (rows : ∀ r, R r → V.Ordinal r ∧ V.Ordinal (h r) ∧ V.sub r (h r) ∧
      sharpEMInterval V J r (h r) (t r)) :
    longBlocks V (fun i => J i ∧ ∃ r, R r ∧ V.mem (h r) i ∧ V.mem i (t r)) := by
  intro d k od ok
  obtain ⟨r,rr,dr,kr⟩ := sharp_actual_em_receiver_above_two (fun _ u => (rows _ u).1) cof od ok
  obtain ⟨orr,_,rh,_,_,F,X,fm,pts,inc⟩ := rows _ rr
  have lift := orr.1 _ dr
  obtain ⟨g,gm,agree⟩ := sharp_restrict_assignment fm lift
  have eq (i : V.obj) (id' : V.mem i d) : V.app g i = V.app F i :=
    map_at gm ((agree i _ id').mp (fm.2 _ (lift _ id')).2)
  refine ⟨g,X,gm,?_,?_⟩
  · intro i id'
    rw [eq _ id']
    obtain ⟨ji,hi,it⟩ := pts _ (lift _ id')
    exact ⟨⟨ji,r,rr,hi,it⟩,(ord _ ji).1 _ hi _ (rh _ kr)⟩
  intro i j id' jd ij
  rw [eq _ id',eq _ jd]
  exact inc _ _ (lift _ id') (lift _ jd) ij

end IU13B2.Dyadic.InternalTree.Loom
