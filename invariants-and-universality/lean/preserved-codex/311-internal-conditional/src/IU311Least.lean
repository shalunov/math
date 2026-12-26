import IU311StreamSwap
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {s t b d L x u a f p q w Catalog : M.obj}

def Minimal (M : Model.{u}) (b t : M.obj) :=
  M.mem t b ∧ ∀ z, M.mem z b → M.sub z t → M.sub t z

theorem short (hs : Small M s) (hb : M.mem s b) : ∃ t, Small M t ∧ Minimal M b t := by
  let P (a : M.obj) := ∃ t, M.mem t b ∧ M.sub t s ∧
    ∀ z, M.mem z b → M.sub z t → ∀ i, M.mem i a → M.mem i t → M.mem i z
  have h : P s := by
    apply hs.induct (P:=P)
    · unfold P
      obj311
    · exact ⟨s,hb,fun _ hi => hi,fun _ _ _ _ he => (M.empty_spec _ he).elim⟩
    rintro a _ ⟨t,ht,ts,keep⟩ i _ _
    by_cases sub : ∃ z, M.mem z b ∧ M.sub z t ∧ ¬ M.mem i z
    · obtain ⟨z,hz,zt,no⟩ := sub
      refine ⟨z,hz,fun _ h => ts _ (zt _ h),fun r hr rz j hj he => ?_⟩
      rcases (adjoin_iff _ _ _).mp hj with h|rfl
      · exact keep _ hr (fun _ h => zt _ (rz _ h)) j h (zt _ he)
      · exact (no he).elim
    · refine ⟨t,ht,ts,fun r hr rt j hj he => ?_⟩
      rcases (adjoin_iff _ _ _).mp hj with h|rfl
      · exact keep _ hr rt _ h he
      · exact Classical.byContradiction fun no => sub ⟨r,hr,rt,no⟩
  obtain ⟨t,ht,ts,h⟩ := h
  exact ⟨t,hs.subset ts,ht,fun z hz zt i hi => h z hz zt i (ts _ hi) hi⟩

def Values (M : Model.{u}) (u : M.obj) :=
  cut M (Cantor M) fun r => ∃ i, M.atPair u i r
theorem mem_values (u r : M.obj) :
    M.mem r (Values M u) ↔ M.mem r (Cantor M) ∧ ∃ i, M.atPair u i r := by
  unfold Values Sets.atPair
  exact mem_cut _ (by obj311) _

theorem values_small (hx : ArrayOn M d x) (hu : Small M u) (hs : M.sub u x) :
    Win M (Values M u) := by
  obtain ⟨a,ha,ad,rfl⟩ := mark_domain hx hu hs
  refine ⟨ha.image (f:=read M x) (by obj311) ?_,fun r h => ((mem_values _ _).mp h).1⟩
  obtain ⟨on,he⟩ := tab_spec a (f:=read M x) (by obj311)
  intro y
  rw [mem_values]
  constructor
  · rintro ⟨_,i,h⟩
    obtain ⟨j,hj,eq⟩ := (on _).mp h
    exact ⟨j,hj,by rw [← he j hj]; exact (op_inj eq).2.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hx.2 _ (ad _ hi),i,(on _).mpr ⟨i,hi,by rw [he _ hi]⟩⟩

/-- The catalog is any set of triples (slot domain, list table, board).
It need not satisfy any genericity property or contain any special board. -/
def Witness (M : Model.{u}) (Catalog w d L x u : M.obj) :=
  M.mem (M.ordered d (M.ordered L x)) Catalog ∧ ArrayOn M d x ∧
    Small M u ∧ M.sub u x ∧ M.mem w (Labels M d u L)
def Witnesses (M : Model.{u}) (Catalog w : M.obj) :=
  cut M (M.power (Cantor M)) fun v =>
    ∃ d L x u, Witness M Catalog w d L x u ∧ Values M u = v

theorem mem_witnesses (Catalog w s : M.obj) :
    M.mem s (Witnesses M Catalog w) ↔
      ∃ d L x u, Witness M Catalog w d L x u ∧ Values M u = s := by
  unfold Witnesses Witness Values Sets.atPair
  rw [mem_cut _ (by cross311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,_,_,⟨_,hx,hu,hs,_⟩,rfl⟩ := h
  exact (M.power_spec _ _).mpr (values_small hx hu hs).2

theorem shortest_witness (h : Witness M Catalog w d L x u) :
    ∃ d' L' x' u', Witness M Catalog w d' L' x' u' ∧
      Minimal M (Witnesses M Catalog w) (Values M u') := by
  have he := (mem_witnesses Catalog w _).mpr ⟨_,_,_,_,h,rfl⟩
  obtain ⟨v,_,hv⟩ := short (values_small h.2.1 h.2.2.1 h.2.2.2.1).1 he
  obtain ⟨d',L',x',u',h',rfl⟩ := (mem_witnesses _ _ _).mp hv.1
  exact ⟨_,_,_,_,h',hv⟩

theorem witness_of_good (h : M.mem (M.ordered d (M.ordered L x)) Catalog)
    (hx : ArrayOn M d x) (pass : ¬ M.mem x (Misses M d L))
    (hw : M.mem w (read M L x)) : ∃ u, Witness M Catalog w d L x u := by
  have he : ∀ z, M.mem z (read M L x) ↔
      ∃ u, Small M u ∧ M.sub u x ∧ M.mem z (Labels M d u L) := by
    apply Classical.byContradiction
    intro k
    apply pass
    rw [Misses,mem_cut _ (by cross311)]
    exact ⟨(mem_boards _ _).mpr hx,k⟩
  obtain ⟨u,hu,hs,hv⟩ := (he w).mp hw
  exact ⟨u,h,hx,hu,hs,hv⟩


theorem subloc {c : M.obj} (ha : Locations M q a d f) (hc : M.sub c a) :
    Locations M q c d (fixSlots M c f) := by
  obtain ⟨on,ef⟩ := tab_spec c (f:=read M f) (by obj311)
  unfold fixSlots
  refine ⟨ha.1.subset hc,fun _ h => ha.2.1 _ (hc _ h),on,fun i j hi hj e => ?_,fun i hi => ?_⟩
  · rw [ef _ hi,ef _ hj] at e
    exact ha.2.2.2.1 _ _ (hc _ hi) (hc _ hj) e
  · rw [ef _ hi]
    exact ha.2.2.2.2 _ (hc _ hi)

theorem shared_place {c : M.obj} (ha : Locations M q a d f) (hp : ArrayOn M q p)
    (hc : M.sub c a) (z : M.obj) :
    M.mem z (place M d c f p) ↔ ∃ i, M.mem i c ∧
      z = M.ordered (read M f i) (read M p i) := by
  rw [place,mem_cut _ (by board311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,hi,rfl⟩ := h
  exact pair_mem (ha.2.2.2.2 i (hc _ hi)) (hp.2 i (ha.2.1 _ (hc _ hi)))

theorem subset_values {v : M.obj} (h : M.sub u v) :
    M.sub (Values M u) (Values M v) := by
  intro r hr
  obtain ⟨hc,i,hi⟩ := (mem_values _ _).mp hr
  exact (mem_values _ _).mpr ⟨hc,i,h _ hi⟩

theorem forced_shared {b c e g R y : M.obj} (hp : ArrayOn M q p) (ha : Locations M q a d f)
    (hb : Locations M q b e g) (hc : ∀ i, M.mem i c ↔ M.mem i a ∧ M.mem i b)
    (hl : Witness M Catalog w d L x (place M d a f p))
    (hr : Witness M Catalog w e R y (place M e b g p))
    (hmin : Minimal M (Witnesses M Catalog w) (Values M (place M d a f p)))
    (pass : ¬ M.mem p (BadCross M q a b c d f L e g R)) :
    M.sub (Values M (place M d a f p)) (Values M (place M e b g p)) ∧
    M.mem w (Labels M e (place M e c g p) R) := by
  have cr : Cross M a b c d f L e g R p := Classical.byContradiction fun h =>
    pass ((bad_cross_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hp,h⟩)
  have ca : M.sub c a := fun i hi => ((hc i).mp hi).1
  have sub : M.sub (place M d c f p) (place M d a f p) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (shared_place ha hp ca _).mp hz
    exact (place_iff ha hp _).mpr ⟨_,ca _ hi,rfl⟩
  have left := hl.2.2.2.2
  have right := hr.2.2.2.2
  have wc : Witness M Catalog w d L x (place M d c f p) :=
    ⟨hl.1,hl.2.1,hl.2.2.1.subset sub,fun _ h => hl.2.2.2.1 _ (sub _ h),cr.2 _ right left⟩
  have into := hmin.2 _ ((mem_witnesses _ _ _).mpr ⟨_,_,_,_,wc,rfl⟩) (subset_values sub)
  refine ⟨fun r h => ?_,cr.1 _ left right⟩
  obtain ⟨hreal,j,hj⟩ := (mem_values _ _).mp (into r h)
  obtain ⟨i,hi,eq⟩ := (shared_place ha hp ca _).mp hj
  exact (mem_values _ _).mpr ⟨hreal,read M g i,(place_iff hb hp _).mpr
    ⟨i,((hc i).mp hi).2,by rw [(op_inj eq).2]⟩⟩

end IU311Internal
