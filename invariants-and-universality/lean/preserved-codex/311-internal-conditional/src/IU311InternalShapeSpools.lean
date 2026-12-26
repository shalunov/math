import IU311InternalOrdinalBank

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

theorem Small.powerset {a : M.obj} (ha : Small M a) : Small M (M.power a) := by
  apply ha.induct (P:=fun b => Small M (M.power b))
  · exact dSmall (vPower (V.root M))
  · apply (small_one M.empty).subset
    intro x h
    apply (singleton_iff_value _ _ _).mpr
    exact M.ext _ _ fun j => ⟨fun hj => (M.empty_spec j ((M.power_spec _ _).mp h j hj)).elim,
      fun hj => (M.empty_spec j hj).elim⟩
  intro b _ hb x _ _
  obtain ⟨E,hE⟩ := IU823FO.replace (M.power b) (f:=fun z => adjoin M z x) (by
    unfold adjoin plusSet
    obj311)
  have hs := hb.image (f:=fun z => adjoin M z x) (by unfold adjoin plusSet; obj311)
    (b:=E) (fun y => (hE y).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  apply (hb.union hs).subset
  intro y hy
  have hy' := (M.power_spec _ _).mp hy
  by_cases hx : M.mem x y
  · obtain ⟨z,hz⟩ := sep y (p:=fun q => q ≠ x) (by obj311)
    have zb : M.mem z (M.power b) := by
      apply (M.power_spec _ _).mpr
      intro t ht
      obtain ⟨yt,tx⟩ := (hz t).mp ht
      exact ((adjoin_iff _ _ _).mp (hy' t yt)).resolve_right tx
    have eq : y = adjoin M z x := by
      apply M.ext
      intro t
      rw [adjoin_iff,hz]
      constructor
      · intro h
        by_cases et : t = x
        · exact .inr et
        · exact .inl ⟨h,et⟩
      · exact fun h => h.elim And.left (fun e => e.symm ▸ hx)
    exact (plus_mem _ _ _ _).mpr (.inr ((hE y).mpr ⟨z,zb,eq⟩))
  · exact (plus_mem _ _ _ _).mpr (.inl ((M.power_spec _ _).mpr fun t ht =>
      ((adjoin_iff _ _ _).mp (hy' t ht)).resolve_right fun e => hx (e ▸ ht)))

def shapeRoster (M : Model.{u}) (n t : M.obj) :=
  cut M (M.power n) (fun c => Shape M n t c ∧ c ≠ M.empty)

theorem shapeRoster_exact (n t c : M.obj) :
    M.mem c (shapeRoster M n t) ↔ Shape M n t c ∧ c ≠ M.empty := by
  unfold shapeRoster
  refine (mem_cut _ (by unfold Shape Meet Sets.sub; obj311) _).trans ⟨And.right,?_⟩
  intro h
  refine ⟨(M.power_spec _ _).mpr ?_,h⟩
  rcases h.1 with rfl | ⟨_,_,_,eq⟩
  · exact empty_sub _
  · exact fun i hi => ((eq i).mp hi).1

theorem finite_shapeRoster (n t : M.obj) (hn : M.mem n M.omega) : Small M (shapeRoster M n t) :=
  (small_nat ⟨n,hn⟩).powerset.subset (fun _ h =>
    ((mem_cut _ (by unfold Shape Meet Sets.sub; obj311) _).mp h).1)

theorem all_shapes_finite (n : N M) : Small M (M.power (M.power n.v)) :=
  (small_nat n).powerset.powerset

theorem same_shapeRoster {n s t : M.obj} (h : EqualShape M n s t) :
    shapeRoster M n s = shapeRoster M n t :=
  M.ext _ _ fun c => (shapeRoster_exact n s c).trans ((and_congr (h c) Iff.rfl).trans
    (shapeRoster_exact n t c).symm)

def streamSlots (M : Model.{u}) (C : M.obj) :=
  cut M (PairBound M C M.omega) fun z => ∃ c k, M.mem c C ∧ M.mem k M.omega ∧ z = M.ordered c k

theorem streamSlots_exact (C z : M.obj) :
    M.mem z (streamSlots M C) ↔ ∃ c k, M.mem c C ∧ M.mem k M.omega ∧ z = M.ordered c k := by
  unfold streamSlots
  exact (mem_cut _ (by obj311) _).trans ⟨And.right,fun h => ⟨by
    obtain ⟨c,k,hc,hk,rfl⟩ := h
    exact pair_mem hc hk,h⟩⟩

def firstCode (M : Model.{u}) (z : M.obj) :=
  pick M.empty fun c => ∃ k, z = M.ordered c k
def secondCode (M : Model.{u}) (z : M.obj) :=
  pick M.empty fun k => ∃ c, z = M.ordered c k

theorem firstCode_exact (M : Model.{u}) (c k : M.obj) :
    firstCode M (M.ordered c k) = c := by
  apply pick_spec ⟨k,rfl⟩
  rintro _ ⟨_,he⟩
  exact (op_inj he).1.symm
theorem secondCode_exact (M : Model.{u}) (c k : M.obj) :
    secondCode M (M.ordered c k) = k := by
  apply pick_spec ⟨c,rfl⟩
  rintro _ ⟨_,he⟩
  exact (op_inj he).2.symm

theorem vFirstCode : V (base M) (firstCode M) := by
  unfold firstCode
  apply V.pick (V.const _)
  obj311
theorem vSecondCode : V (base M) (secondCode M) := by
  unfold secondCode
  apply V.pick (V.const _)
  obj311

def streamLayout (M : Model.{u}) (C : M.obj) :=
  tab M (streamSlots M C) (firstCode M)

theorem streamLayout_read (C c k : M.obj) (hc : M.mem c C) (hk : M.mem k M.omega) :
    read M (streamLayout M C) (M.ordered c k) = c := by
  have e := (tab_spec _ vFirstCode).2 _ ((streamSlots_exact C _).mpr ⟨c,k,hc,hk,rfl⟩)
  exact e.trans (firstCode_exact _ _ _)

theorem streamLayout_number {C : M.obj} (h : Small M C) :
    ∃ f, On M (streamSlots M C) f ∧ Injects M (streamSlots M C) f ∧
      ∀ i, M.mem i (streamSlots M C) → M.mem (read M f i) M.omega := by
  obtain ⟨n,hmap,_,inj,within⟩ := h
  let code (z : M.obj) := cp (asN M (read M hmap (firstCode M z))) (asN M (secondCode M z))
  have v : Num (base M) code := by
    unfold code
    exact (Num.norm ((V.const hmap).rd vFirstCode)).cp (Num.norm vSecondCode)
  obtain ⟨f,hf,e⟩ := map_exists (streamSlots M C) v
  refine ⟨f,hf,?_,fun i hi => (e i hi).symm ▸ (code i).ok⟩
  intro x y hx hy xy
  have he := (e x hx).symm.trans (xy.trans (e y hy))
  obtain ⟨c,k,hc,hk,rfl⟩ := (streamSlots_exact C x).mp hx
  obtain ⟨a,b,ha,hb,rfl⟩ := (streamSlots_exact C y).mp hy
  have eq := N.ext he
  unfold code at eq
  rw [firstCode_exact,firstCode_exact,secondCode_exact,secondCode_exact] at eq
  have nL := congrArg lo eq
  have nR := congrArg hi eq
  rw [lo_cp,lo_cp] at nL
  rw [hi_cp,hi_cp] at nR
  have ec' := congrArg N.v nL
  rw [show asN M (read M hmap c) = (⟨read M hmap c,bounded_nat n _ (within _ hc)⟩ : N M) from asN_v ⟨_,_⟩,
      show asN M (read M hmap a) = (⟨read M hmap a,bounded_nat n _ (within _ ha)⟩ : N M) from asN_v ⟨_,_⟩] at ec'
  have ek := congrArg N.v nR
  rw [show asN M k = (⟨k,hk⟩ : N M) from asN_v ⟨_,_⟩,show asN M b = (⟨b,hb⟩ : N M) from asN_v ⟨_,_⟩] at ek
  have ek' : k = b := ek
  rw [inj c a hc ha ec',ek']

theorem streamLayout_rich (C : M.obj) : Rich M (streamSlots M C) (streamLayout M C) := by
  apply stream_rich
  intro i hi k
  obtain ⟨c,j,hc,hj,rfl⟩ := (streamSlots_exact C i).mp hi
  rw [streamLayout_read C c j hc hj]
  exact ⟨(streamSlots_exact C _).mpr ⟨c,k.v,hc,k.ok,rfl⟩,streamLayout_read C c k.v hc k.ok⟩

theorem actual_shape_spools (ad : AD M) {n t : M.obj} (hn : M.mem n M.omega) :
    ∃ d layout, Streams M d layout ∧ Occupied M n t d layout ∧
      ∀ c, M.mem c (shapeRoster M n t) ↔ ∃ i, M.mem i d ∧ read M layout i = c := by
  let C := shapeRoster M n t
  refine ⟨streamSlots M C,streamLayout M C,
    Streams.of_AD ad (streamLayout_number (finite_shapeRoster n t hn)) (streamLayout_rich C),?_,?_⟩
  · intro i hi
    obtain ⟨c,k,hc,hk,rfl⟩ := (streamSlots_exact C i).mp hi
    rw [streamLayout_read C c k hc hk]
    exact (shapeRoster_exact _ _ _).mp hc
  · intro c
    constructor
    · intro h
      exact ⟨_,(streamSlots_exact C _).mpr ⟨c,(0 : N M).v,h,(0 : N M).ok,rfl⟩,
        streamLayout_read C c _ h (0 : N M).ok⟩
    · rintro ⟨i,hi,eq⟩
      obtain ⟨z,k,hz,hk,rfl⟩ := (streamSlots_exact C i).mp hi
      rw [streamLayout_read C z k hz hk] at eq
      exact eq ▸ hz

end IU311Internal

#print axioms IU311Internal.actual_shape_spools
