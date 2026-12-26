import IU311InternalMixedCopy

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3050000
set_option maxRecDepth 9900

variable {d n t p x u : M.obj}

theorem place_from_values {m : N M} (hx : ArrayOn M d x) (ix : Injects M d x)
    (sub : M.sub u x) (pr : ArrayOn M m.v p) (pi : Injects M m.v p)
    (cover : ∀ z, M.mem z (Values M u) → ∃ i, M.mem i m.v ∧ read M p i = z) :
    ∃ a f, Locations M m.v a d f ∧ place M d a f p = u ∧
      ∀ i, M.mem i a ↔ M.mem i m.v ∧ M.mem (read M p i) (Values M u) := by
  let a := cut M m.v (fun i => M.mem (read M p i) (Values M u))
  have spec (i) : M.mem i a ↔ M.mem i m.v ∧ M.mem (read M p i) (Values M u) :=
    mem_cut _ (by obj311) _
  let v (i : M.obj) := slotOfValue M d x (read M p i)
  obtain ⟨f,fo,fe⟩ := map_exists a (f:=v) (vSlotOfValue ((V.const p).rd (V.root M)))
  have at_i (i : M.obj) (hi : M.mem i a) : M.mem (read M f i) d ∧
      read M x (read M f i) = read M p i := by
    obtain ⟨_,j,has⟩ := (mem_values _ _).mp ((spec i).mp hi).2
    obtain ⟨k,hk,e⟩ := (hx.1 _).mp (sub _ has)
    have q := op_inj e
    rw [fe _ hi]
    exact slotOfValue_found ix ⟨k,hk,q.2.symm⟩
  have loc : Locations M m.v a d f := by
    refine ⟨(small_nat m).subset (fun i hi => ((spec i).mp hi).1),
      fun i hi => ((spec i).mp hi).1,fo,?_,fun i hi => (at_i i hi).1⟩
    intro i j hi hj eq
    apply pi _ _ ((spec i).mp hi).1 ((spec j).mp hj).1
    exact (at_i i hi).2.symm.trans (eq ▸ (at_i j hj).2)
  refine ⟨a,f,loc,M.ext _ _ (fun z => ?_),spec⟩
  rw [place_iff loc pr]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨_,j,has⟩ := (mem_values _ _).mp ((spec i).mp hi).2
    obtain ⟨k,hk,e⟩ := (hx.1 _).mp (sub _ has)
    obtain ⟨rfl,eq⟩ := op_inj e
    have p' : read M f i = j := ix _ _ (at_i i hi).1 hk ((at_i i hi).2.trans eq)
    rwa [p']
  · intro hz
    obtain ⟨j,jd,rfl⟩ := (hx.1 _).mp (sub _ hz)
    have rv := (mem_values _ _).mpr ⟨hx.2 _ jd,j,hz⟩
    obtain ⟨i,im,e⟩ := cover _ rv
    let ia := (spec i).mpr ⟨im,e.symm ▸ rv⟩
    refine ⟨i,ia,?_⟩
    rw [ix _ _ (at_i i ia).1 jd ((at_i i ia).2.trans e),e]

theorem array_point_in_pool {P K layout t x : M.obj} (raw : Raw M P K)
    (ht : Vector M n t) (en : Enumerates M d layout n (act M (build M (rawBank M P)) n t) x)
    (different : ∀ i, M.mem i d → read M layout i ≠ M.empty) :
    ∀ i, M.mem i d → InPool M P (read M x i) := by
  intro i hi
  obtain ⟨k,kin,e⟩ := seen_of_color (different _ hi) (en.2.2.1 _ hi)
  rw [(act_spec _ _ _).2 _ kin,(build_spec _).2 _ (ht.2 _ kin),batch_spec (rawSupply raw).1] at e
  obtain ⟨D,hD,_,u,v,e⟩ := e
  exact ⟨v,enc M D u,enc_real _ _,((rawBank_spec P).2 D hD u v).symm.trans e⟩

theorem values_place_mem {m : N M} {p g b : M.obj} (loc : Locations M m.v b d g)
    (pr : ArrayOn M m.v p) (i : M.obj) (hi : M.mem i b) :
    M.mem (read M p i) (Values M (place M d b g p)) :=
  (mem_values _ _).mpr ⟨pr.2 _ (loc.2.1 _ hi),read M g i,(place_iff loc pr _).mpr ⟨i,hi,rfl⟩⟩

theorem values_place_read {m : N M} {p g b z : M.obj} (loc : Locations M m.v b d g)
    (pr : ArrayOn M m.v p) :
    M.mem z (Values M (place M d b g p)) ↔ ∃ i, M.mem i b ∧ read M p i = z := by
  refine ⟨?_,fun ⟨i,hi,eq⟩ => eq ▸ values_place_mem loc pr i hi⟩
  rintro h
  obtain ⟨_,k,havePair⟩ := (mem_values _ _).mp h
  obtain ⟨i,hi,eq⟩ := (place_iff loc pr _).mp havePair
  exact ⟨i,hi,(op_inj eq).2.symm⟩

theorem mark_on_overlap {I ar L J len O P K : M.obj} (mix : OnMixedCopy M I ar L J len O P K)
    {p q : N M} {i j x y u v w : M.obj}
    (hi : M.mem i I) (hj : M.mem j I) (ni : read M ar i = (lo p).v) (nj : read M ar j = (lo q).v)
    (hx : ArrayOn M (patternDomain M p) x) (ix : Injects M (patternDomain M p) x)
    (hy : ArrayOn M (patternDomain M q) y) (iy : Injects M (patternDomain M q) y)
    (hasP : ∀ k, M.mem k (patternDomain M p) → InPool M P (read M x k))
    (hasQ : ∀ k, M.mem k (patternDomain M q) → InPool M P (read M y k))
    (smallU : Small M u) (smallV : Small M v) (ux : M.sub u x) (vy : M.sub v y)
    (wu : M.mem w (Labels M (patternDomain M p) u (listAtPattern M ar L p i)))
    (wv : M.mem w (Labels M (patternDomain M q) v (listAtPattern M ar L q j))) :
    ∃ u' v', Small M u' ∧ Small M v' ∧ M.sub u' u ∧ M.sub v' v ∧
      (∀ z, M.mem z (Values M u') ↔ M.mem z (Values M u) ∧ M.mem z (Values M v)) ∧
      (∀ z, M.mem z (Values M v') ↔ M.mem z (Values M u) ∧ M.mem z (Values M v)) ∧
      M.mem w (Labels M (patternDomain M p) u' (listAtPattern M ar L p i)) ∧
      M.mem w (Labels M (patternDomain M q) v' (listAtPattern M ar L q j)) := by
  let A := plusSet M (Values M u) (Values M v)
  have sm := (values_small hx smallU ux).1.union (values_small hy smallV vy).1
  obtain ⟨m,h,roster⟩ := finite_roster (a:=A) sm
  have hh : ArrayOn M m.v h := by
    refine ⟨roster.on,fun k hk => ?_⟩
    have e := (roster.range _).mpr ⟨k,hk,rfl⟩
    exact ((plus_mem _ _ _ _).mp e).elim ((values_small hx smallU ux).2 _) ((values_small hy smallV vy).2 _)
  obtain ⟨a,f,lf,fu,da⟩ := place_from_values hx ix ux hh roster.inj
    (fun z hz => (roster.range z).mp ((plus_mem _ _ _ _).mpr (.inl hz)))
  obtain ⟨b,g,lg,gv,db⟩ := place_from_values hy iy vy hh roster.inj
    (fun z hz => (roster.range z).mp ((plus_mem _ _ _ _).mpr (.inr hz)))
  have hpool (i) (im : M.mem i m.v) : InPool M P (read M h i) := by
    have value := (roster.range _).mpr ⟨i,im,rfl⟩
    rcases (plus_mem _ _ _ _).mp value with a' | b'
    · obtain ⟨_,j,pair⟩ := (mem_values _ _).mp a'
      obtain ⟨k,hk,e⟩ := (hx.1 _).mp (ux _ pair)
      exact (op_inj e).2.symm ▸ hasP k hk
    · obtain ⟨_,j,pair⟩ := (mem_values _ _).mp b'
      obtain ⟨k,hk,e⟩ := (hy.1 _).mp (vy _ pair)
      exact (op_inj e).2.symm ▸ hasQ k hk
  let c := commonRoles M a b
  have ca : M.sub c a := fun i hi => ((commonRoles_exact _ _ _).mp hi).1
  have cb : M.sub c b := fun i hi => ((commonRoles_exact _ _ _).mp hi).2
  let uc := place M (patternDomain M p) c f h
  let vc := place M (patternDomain M q) c g h
  have cross := mix.2.2 m p q a b f g h lf lg hh roster.inj hpool i hi ni j hj nj
  rw [← fu] at wu
  rw [← gv] at wv
  have labelL := cross.1 w wu wv
  have labelR := cross.2 w wv wu
  have lr (z) : M.mem z (Values M u) ∧ M.mem z (Values M v) ↔
      ∃ k, M.mem k c ∧ read M h k = z := by
    constructor
    · rintro ⟨hu,hv⟩
      obtain ⟨k,hk,rfl⟩ := (roster.range z).mp ((plus_mem _ _ _ _).mpr (.inl hu))
      exact ⟨k,(commonRoles_exact _ _ _).mpr ⟨(da _).mpr ⟨hk,hu⟩,(db _).mpr ⟨hk,hv⟩⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨((da _).mp (ca _ hk)).2,((db _).mp (cb _ hk)).2⟩
  refine ⟨uc,vc,(shrink_mark lf hh ca).1,(shrink_mark lg hh cb).1,?_,?_,?_,?_,labelR,labelL⟩
  · intro z hz
    obtain ⟨k,hk,e⟩ := (shared_place lf hh ca z).mp hz
    rw [← fu]
    exact (place_iff lf hh _).mpr ⟨k,ca _ hk,e⟩
  · intro z hz
    obtain ⟨k,hk,e⟩ := (shared_place lg hh cb z).mp hz
    rw [← gv]
    exact (place_iff lg hh _).mpr ⟨k,cb _ hk,e⟩
  · intro z
    unfold uc
    rw [← (place_fixed_role (d:=patternDomain M p) (a:=c) (f:=f) (x:=h))]
    exact (values_place_read (subloc lf ca) hh).trans (lr z).symm
  · intro z
    unfold vc
    rw [← (place_fixed_role (d:=patternDomain M q) (a:=c) (f:=g) (x:=h))]
    exact (values_place_read (subloc lg cb) hh).trans (lr z).symm

end IU311Internal

#print axioms IU311Internal.place_from_values
#print axioms IU311Internal.mark_on_overlap
