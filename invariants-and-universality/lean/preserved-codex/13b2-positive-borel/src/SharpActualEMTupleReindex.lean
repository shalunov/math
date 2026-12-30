import SharpActualEMTupleRepeat
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P : V.obj → Prop} {U B i n v s t C S l k z : V.obj}

/-- The subtuple itself is an internal map on the entire index set. -/
private theorem emLaterReindex (ls : sharpEMFrameLater V U P i v s)
    (lm : V.Map l n v)
    (inc : ∀ h m, V.mem h n → V.mem m n → V.mem h m → V.mem (V.app l h) (V.app l m)) :
    ∃ a, sharpEMFrameLater V U P i n a ∧ ∀ h, V.mem h n → V.app a h = V.app s (V.app l h) := by
  obtain ⟨a,r⟩ := V.relate n U (push l (V.env s))
    (fun w => ∃ m, V.atPair (w 2) (w 0) m ∧ V.atPair (w 3) m (w 1)) (by int16410)
  change V.Rel n U a (fun h x => ∃ m, V.atPair l h m ∧ V.atPair s m x) at r
  obtain ⟨am,read⟩ := r.map (fun h hn => by
    obtain ⟨mv,hm⟩ := lm.2 h hn
    obtain ⟨xu,mx⟩ := ls.1.2 _ mv
    refine ⟨_,xu,⟨_,hm,mx⟩,?_⟩
    rintro y _ ⟨j,hj,jy⟩
    rw [map_at lm hj,map_at ls.1 jy])
  have value (h : V.obj) (hn : V.mem h n) : V.app a h = V.app s (V.app l h) := by
    obtain ⟨j,hj,jy⟩ := read h hn
    rw [map_at lm hj,map_at ls.1 jy]
  refine ⟨a,⟨am,?_,?_⟩,value⟩
  · intro h hn
    rw [value h hn]
    exact ls.2.1 _ (lm.2 _ hn).1
  · intro h m hn mn hm
    rw [value h hn,value m mn]
    exact ls.2.2 _ _ (lm.2 _ hn).1 (lm.2 _ mn).1 (inc _ _ hn mn hm)

/-- Reindexing both tuples along the same increasing graph preserves
agreement. A varying slot keeps the same index in both larger tuples. -/
theorem sharp_actual_em_tuple_reindex (ls : sharpEMFrameLater V U P i v s)
    (lt : sharpEMFrameLater V U P i v t)
    (agree : sharpEMTupleAgreement V B i v U C S s t)
    (lm : V.Map l n v)
    (inc : ∀ h m, V.mem h n → V.mem m n → V.mem h m → V.mem (V.app l h) (V.app l m)) :
    ∃ a b, sharpEMFrameLater V U P i n a ∧ sharpEMFrameLater V U P i n b ∧
      (∀ k, V.mem k n → V.app a k = V.app s (V.app l k) ∧ V.app b k = V.app t (V.app l k)) ∧
      sharpEMTupleAgreement V B i n U C S a b := by
  obtain ⟨a,la,sa⟩ := emLaterReindex ls lm inc
  obtain ⟨b,lb,tb⟩ := emLaterReindex lt lm inc
  refine ⟨a,b,la,lb,fun k kn => ⟨sa k kn,tb k kn⟩,?_⟩
  intro g h gm hm varies
  refine agree g h gm hm ?_
  intro r rw'
  rcases varies r rw' with fixed|⟨k,kn,kg,kh⟩
  · exact .inl fixed
  · exact .inr ⟨_,(lm.2 _ kn).1,(sa k kn).symm.trans kg,(tb k kn).symm.trans kh⟩

/-- When k selects the only possible change, every other selected
position agrees, including for nonstandard internal lengths. -/
theorem sharp_actual_em_tuple_reindex_step (ls : sharpEMFrameLater V U P i v s)
    (lt : sharpEMFrameLater V U P i v t)
    (agree : sharpEMTupleAgreement V B i v U C S s t)
    (lm : V.Map l n v)
    (inc : ∀ h m, V.mem h n → V.mem m n → V.mem h m → V.mem (V.app l h) (V.app l m))
    (vn : V.mem n V.omega) (kn : V.mem k n) (lk : V.app l k = z)
    (same : ∀ h, V.mem h v → h ≠ z → V.app s h = V.app t h) :
    ∃ a b, sharpEMFrameLater V U P i n a ∧ sharpEMFrameLater V U P i n b ∧
      V.app a k = V.app s z ∧ V.app b k = V.app t z ∧
      (∀ h, V.mem h n → h ≠ k → V.app a h = V.app b h) ∧
      sharpEMTupleAgreement V B i n U C S a b := by
  obtain ⟨a,b,la,lb,read,e⟩ := sharp_actual_em_tuple_reindex ls lt agree lm inc
  obtain ⟨ak,bk⟩ := read k kn
  rw [lk] at ak bk
  refine ⟨a,b,la,lb,ak,bk,?_,e⟩
  intro h hn ne
  rw [(read h hn).1,(read h hn).2]
  apply same _ (lm.2 _ hn).1
  intro eq
  have hh := eq.trans lk.symm
  rcases (ord_mem V.omega_ord vn).2.2 _ _ hn kn with he|hk|kh
  · exact ne he
  · exact IU16410.not_self V _ (hh ▸ inc _ _ hn kn hk)
  · exact IU16410.not_self V _ (hh ▸ inc _ _ kn hn kh)

end IU13B2.Dyadic.InternalTree.Loom
