import IU311InternalPoolSections

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 5000

variable {d a b g n t layout P K x : M.obj}

structure ColoredMark (M : Model.{u}) (d n t' layout a x : M.obj) : Prop where
  small : Small M a
  slots : M.sub a d
  array : ArrayOn M a x
  injective : Injects M a x
  color : ∀ i, M.mem i a → Col M n t' (read M x i) (read M layout i)

theorem marked_values_in_pool (hp : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout)
    (mark : ColoredMark M d n (act M (build M (rawBank M P)) n t) layout a x) :
    ∀ i, M.mem i a → InPool M P (read M x i) := by
  intro i hi
  have hn := (occ _ (mark.slots _ hi)).2
  have some : ∃ k, M.mem k (read M layout i) := by
    apply Classical.byContradiction
    exact fun e => hn (M.ext _ _ fun k =>
      ⟨fun hk => (e ⟨_,hk⟩).elim,fun hk => (M.empty_spec _ hk).elim⟩)
  obtain ⟨k,hk⟩ := some
  obtain ⟨kin,belongs⟩ := (mark.color i hi k).mp hk
  rw [(act_spec _ _ _).2 _ kin,(build_spec _).2 _ (ht.2 k kin),batch_spec (rawSupply hp).1] at belongs
  obtain ⟨D,hD,_,u,v,e⟩ := belongs
  exact ⟨v,enc M D u,enc_real _ _,((rawBank_spec P).2 D hD u v).symm.trans e⟩

theorem plus_array {a b x y : M.obj} (hx : ArrayOn M a x) (hy : ArrayOn M b y)
    (dis : ∀ i, M.mem i a → ¬ M.mem i b) :
    ArrayOn M (plusSet M a b) (plusSet M x y) ∧
      (∀ i, M.mem i a → read M (plusSet M x y) i = read M x i) ∧
      (∀ i, M.mem i b → read M (plusSet M x y) i = read M y i) := by
  have unique (i v w : M.obj) (p : M.atPair (plusSet M x y) i v)
      (q : M.atPair (plusSet M x y) i w) : v = w := by
    rcases (plus_mem M x y _).mp p with hp|hp <;> rcases (plus_mem M x y _).mp q with hq|hq
    · exact (read_on hx.1 hp).symm.trans (read_on hx.1 hq)
    · obtain ⟨i',h,e⟩ := (hx.1 _).mp hp
      obtain ⟨j',h',e'⟩ := (hy.1 _).mp hq
      obtain rfl := (op_inj e).1
      obtain rfl := (op_inj e').1
      exact (dis i h h').elim
    · obtain ⟨i',h,e⟩ := (hy.1 _).mp hp
      obtain ⟨j',h',e'⟩ := (hx.1 _).mp hq
      obtain rfl := (op_inj e).1
      obtain rfl := (op_inj e').1
      exact (dis i h' h).elim
    · exact (read_on hy.1 hp).symm.trans (read_on hy.1 hq)
  have ev (i v : M.obj) (p : M.atPair (plusSet M x y) i v) :
      read M (plusSet M x y) i = v :=
    pick_spec p fun w q => unique i w v q p
  have l (i) (hi : M.mem i a) : read M (plusSet M x y) i = read M x i :=
    ev _ _ ((plus_mem M x y _).mpr (.inl ((hx.1 _).mpr ⟨i,hi,rfl⟩)))
  have r (i) (hi : M.mem i b) : read M (plusSet M x y) i = read M y i :=
    ev _ _ ((plus_mem M x y _).mpr (.inr ((hy.1 _).mpr ⟨i,hi,rfl⟩)))
  refine ⟨⟨fun z => ⟨?_,?_⟩,fun i hi => ?_⟩,l,r⟩
  · intro h
    rcases (plus_mem M x y _).mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := (hx.1 _).mp h
      exact ⟨i,(plus_mem M a b _).mpr (.inl hi),by rw [l _ hi]⟩
    · obtain ⟨i,hi,rfl⟩ := (hy.1 _).mp h
      exact ⟨i,(plus_mem M a b _).mpr (.inr hi),by rw [r _ hi]⟩
  · rintro ⟨i,hi,rfl⟩
    rcases (plus_mem M a b _).mp hi with h|h
    · rw [l _ h]
      exact (plus_mem M x y _).mpr (.inl ((hx.1 _).mpr ⟨i,h,rfl⟩))
    · rw [r _ h]
      exact (plus_mem M x y _).mpr (.inr ((hy.1 _).mpr ⟨i,h,rfl⟩))
  · rcases (plus_mem M a b _).mp hi with h|h
    · rw [l _ h]
      exact hx.2 _ h
    · rw [r _ h]
      exact hy.2 _ h

theorem filled_extends_mark {t' c z : M.obj}
    (mark : ColoredMark M d n t' layout a x)
    (hc : Small M c) (cd : M.sub c d) (dis : ∀ i, M.mem i a → ¬ M.mem i c)
    (filled : Filled M n t' c layout (Values M x) z) :
    ColoredMark M d n t' layout (plusSet M a c) (plusSet M x z) := by
  obtain ⟨arr,left,right⟩ := plus_array mark.array filled.1 dis
  refine ⟨mark.small.union hc,fun i h => ((plus_mem _ _ _ _).mp h).elim (mark.slots i) (cd i),
    arr,?_,?_⟩
  · intro i j hi hj e
    rcases (plus_mem _ _ _ _).mp hi with h|h <;> rcases (plus_mem _ _ _ _).mp hj with h'|h'
    · rw [left _ h,left _ h'] at e
      exact mark.injective _ _ h h' e
    · rw [left _ h,right _ h'] at e
      exact ((filled.2.2 _ h').2 (e ▸ values_array mark.array _ h)).elim
    · rw [right _ h,left _ h'] at e
      exact ((filled.2.2 _ h).2 (e.symm ▸ values_array mark.array _ h')).elim
    · rw [right _ h,right _ h'] at e
      exact filled.2.1 _ _ h h' e
  · intro i hi
    rcases (plus_mem _ _ _ _).mp hi with h|h
    · rw [left _ h]
      exact mark.color _ h
    · rw [right _ h]
      exact (filled.2.2 _ h).1

theorem restrict_fits {c a b x z : M.obj} (sub : M.sub a b) (ca : M.sub c a) (onZ : On M c z)
    (hx : Fits M b z x) :
    Fits M a z (fixSlots M a x) := by
  refine ⟨restrict_array sub hx.1,fun e ez => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (onZ _).mp ez
  have hf := (tab_spec a (f:=read M x) (by obj311))
  change M.mem (M.ordered i (read M z i)) (tab M a (read M x))
  rw [← read_on hx.1.1 (hx.2 _ ez),← hf.2 _ (ca _ hi)]
  exact (hf.1 _).mpr ⟨i,ca _ hi,rfl⟩

theorem finite_test_extension {G : M.obj} (hp : Raw M P K) (ht : Vector M n t)
    (occ : Occupied M n t d layout) (good : RawGoodSections M d G P)
    (mark : ColoredMark M d n (act M (build M (rawBank M P)) n t) layout a x) (j : N M) :
    ∃ c z, ColoredMark M d n (act M (build M (rawBank M P)) n t) layout c z ∧
      M.sub a c ∧ M.sub x z ∧
      ∀ y, Fits M d z y → M.mem y (read M G j.v) := by
  let b := finiteComplement M d a
  have sp : Split M d a b := complement_splits mark.slots
  let U := tailSet M d a b x (read M G j.v)
  have tail : OpenRel M b M.empty U ∧ DenseRel M b M.empty U :=
    good a x mark.small mark.slots mark.array (marked_values_in_pool hp ht occ mark) mark.injective j
  have singleton : Small M (M.singleton U) := by
    have e : adjoin M M.empty U = M.singleton U := M.ext _ _ fun v =>
      (adjoin_iff _ _ _).trans ⟨fun h => h.elim (fun h => (M.empty_spec _ h).elim) (fun e =>
        (M.pair_spec _ _ _).mpr (.inl e)),fun h => .inr (((M.pair_spec _ _ _).mp h).elim id id)⟩
    rw [← e]
    exact (small_empty M).add U
  obtain ⟨c,z,small,cb,filled,hit⟩ := fill_sections (T:=M.singleton U) (rawSupply hp).1 ht
    (fun i hi => occ _ (sp.right _ hi)) (finite_values mark.small mark.array) singleton
    (fun V hV => by
      have eq : V = U := ((M.pair_spec _ _ _).mp hV).elim id id
      exact eq.symm ▸ tail)
  have dis (i) (hi : M.mem i a) : ¬ M.mem i c := fun e => sp.2 i hi (cb _ e)
  refine ⟨plusSet M a c,plusSet M x z,filled_extends_mark mark small
      (fun i hi => sp.right _ (cb _ hi)) dis filled,
    fun _ hi => (plus_mem _ _ _ _).mpr (.inl hi),
    fun _ hi => (plus_mem _ _ _ _).mpr (.inl hi),fun y hy => ?_⟩
  have xsub : M.sub x y := fun _ h => hy.2 _ ((plus_mem _ _ _ _).mpr (.inl h))
  have zsub : M.sub z y := fun _ h => hy.2 _ ((plus_mem _ _ _ _).mpr (.inr h))
  have contains : Fits M b z (fixSlots M b y) := restrict_fits sp.right cb filled.1.1 ⟨hy.1,zsub⟩
  have mem := hit _ contains U ((M.pair_spec _ _ _).mpr (.inl rfl))
  have e : fixSlots M a y = x := by
    have tf := tab_spec a (f:=read M y) (by obj311)
    apply On.ext tf.1 mark.array.1
    intro i hi
    rw [tf.2 _ hi]
    exact read_on hy.1.1 (xsub _ ((mark.array.1 _).mpr ⟨i,hi,rfl⟩))
  have p := (tail_iff contains.1 _ _ _ _).mp mem
  rwa [← e,sp.merge hy.1] at p

end IU311Internal

#print axioms IU311Internal.finite_test_extension
