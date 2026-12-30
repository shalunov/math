import RelayShortSupportDirectedNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DistinctSeedCoordinates (M : ZFCModel.{0}) (s : M.obj) :=
  ∀ i j x, M.atPair s i x → M.atPair s j x → i = j

def DistinctFiniteSeed (M : ZFCModel.{0}) (A s : M.obj) :=
  FiniteSeedDomain M A s ∧ DistinctSeedCoordinates M s

theorem actual_seed_append_fresh {n A r x : M.obj}
    (rm : M.Map r n A) (rd : DistinctSeedCoordinates M r)
    (xa : M.mem x A) (notSeen : ¬ RangeSeen M r x) :
    ∃ t, M.Map t (M.succ n) A ∧ DistinctSeedCoordinates M t ∧
      RangeSeen M t x ∧ ∀ y, RangeSeen M r y → RangeSeen M t y := by
  obtain ⟨t,tm,tx,read⟩ := gstar_append rm xa
  have old i (ii : M.mem i n) y : M.atPair t i y ↔ M.atPair r i y := by
    constructor
    · intro h
      have eq := (read _ ii).symm.trans (map_at tm h)
      exact eq ▸ (rm.2 _ ii).2
    · intro h
      have eq := (read _ ii).trans (map_at rm h)
      exact eq ▸ (tm.2 _ ((M.mem_succ _ _).mpr (.inl ii))).2
  refine ⟨t,tm,?_,⟨n,tx ▸ (tm.2 _ (at_top _ _)).2⟩,?_⟩
  · intro i j y iy jy
    have iN := (pair_domain tm iy).1
    have jN := (pair_domain tm jy).1
    rcases (M.mem_succ _ _).mp iN with ii|rfl <;>
      rcases (M.mem_succ _ _).mp jN with jj|rfl
    · exact rd _ _ _ ((old _ ii _).mp iy) ((old _ jj _).mp jy)
    · have eq := tx.symm.trans (map_at tm jy)
      exact (notSeen ⟨i,eq.symm ▸ (old _ ii _).mp iy⟩).elim
    · have eq := tx.symm.trans (map_at tm iy)
      exact (notSeen ⟨j,eq.symm ▸ (old _ jj _).mp jy⟩).elim
    · rfl
  · rintro y ⟨i,iy⟩
    exact ⟨i,(old _ (pair_domain rm iy).1 _).mpr iy⟩

theorem actual_distinct_seed_merge {A f g : M.obj}
    (fm : DistinctFiniteSeed M A f) (gm : FiniteSeedDomain M A g) :
    ∃ r, DistinctFiniteSeed M A r ∧
      (∀ x, RangeSeen M f x → RangeSeen M r x) ∧
      (∀ x, RangeSeen M g x → RangeSeen M r x) := by
  obtain ⟨⟨n,nw,fn⟩,fd⟩ := fm
  obtain ⟨m,mw,gn⟩ := gm
  let P := fun q : Nat → M.obj =>
    StageLE M (q 0) (q 1) →
    ∃ k r, M.mem k (q 2) ∧ LevyGraph M r k (q 3) ∧ DistinctSeedCoordinates M r ∧
      (∀ x, RangeSeen M (q 4) x → RangeSeen M r x) ∧
      (∀ j x, M.mem j (q 0) → M.atPair (q 5) j x → RangeSeen M r x)
  have form : M.D P := by unfold P StageLE LevyGraph RangeSeen DistinctSeedCoordinates; sets16410
  have h := M.induct (push m (push M.omega (push A (push f (M.env g))))) P form ?_ ?_ m mw
  obtain ⟨k,r,kw,kr,dis,rF,rG⟩ := h (.inl rfl)
  exact ⟨r,⟨⟨k,kw,kr⟩,dis⟩,rF,fun x ⟨j,jx⟩ => rG _ _ (pair_domain gn.map jx).1 jx⟩
  · intro _
    exact ⟨n,f,nw,fn,fd,fun _ h => h,fun j _ e _ => (M.laws.empty_spec j e).elim⟩
  · intro j jw ih le
    change StageLE M (M.succ j) m at le
    have jm : M.mem j m := le.elim (fun eq => eq ▸ at_top _ _)
      (fun lt => (ord_mem M.omega_ord mw).1 _ lt _ (at_top _ _))
    obtain ⟨k,r,kw,kr,dis,rF,rG⟩ := ih (show StageLE M j m from .inr jm)
    by_cases old : RangeSeen M r (M.app g j)
    · refine ⟨k,r,kw,kr,dis,rF,?_⟩
      intro l x lj lx
      change M.mem l (M.succ j) at lj
      rcases (M.mem_succ _ _).mp lj with lt|rfl
      · exact rG _ _ lt lx
      · exact (map_at gn.map lx) ▸ old
    · obtain ⟨t,tm,td,hit,carry⟩ := actual_seed_append_fresh kr.map dis (gn.map.2 _ jm).1 old
      refine ⟨_,t,M.laws.infinity.1.2 _ kw,LevyGraph.of_map tm,td,fun x h => carry _ (rF _ h),?_⟩
      intro l x lj lx
      change M.mem l (M.succ j) at lj
      rcases (M.mem_succ _ _).mp lj with lt|rfl
      · exact carry _ (rG _ _ lt lx)
      · exact (map_at gn.map lx) ▸ hit

theorem actual_distinct_short_support_stock (A : M.obj) :
    ∃ I R, CodedDirected M I R ∧
      (∀ s, M.mem s I ↔ DistinctFiniteSeed M A s) ∧
      ∀ s t, M.atPair R s t ↔ M.mem s I ∧ M.mem t I ∧
        ∀ x, RangeSeen M s x → RangeSeen M t x := by
  obtain ⟨J,_,_,jj,_⟩ := actual_directed_short_support_stock A
  obtain ⟨I,i⟩ := M.cut J (M.env J) (fun q => DistinctSeedCoordinates M (q 0))
    (by unfold DistinctSeedCoordinates; sets16410)
  have ii s : M.mem s I ↔ DistinctFiniteSeed M A s :=
    (i _).trans (and_congr (jj _) Iff.rfl)
  obtain ⟨R,r⟩ := M.relate I I (M.env I)
    (fun q => ∀ x, RangeSeen M (q 0) x → RangeSeen M (q 1) x)
    (by unfold RangeSeen; sets16410)
  change M.Rel I I R (fun s t => ∀ x, RangeSeen M s x → RangeSeen M t x) at r
  have eq s t : M.atPair R s t ↔ M.mem s I ∧ M.mem t I ∧ ∀ x, RangeSeen M s x → RangeSeen M t x := by
    constructor
    · intro h
      obtain ⟨s',t',si,ti,e⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact ⟨si,ti,(r.2 _ _ si ti).mp h⟩
    · rintro ⟨si,ti,h⟩
      exact (r.2 _ _ si ti).mpr h
  refine ⟨I,R,⟨?_,?_,?_⟩,ii,eq⟩
  · intro s si
    exact (eq _ _).mpr ⟨si,si,fun _ h => h⟩
  · intro s t u st tu
    obtain ⟨si,_,a⟩ := (eq _ _).mp st
    obtain ⟨_,ui,b⟩ := (eq _ _).mp tu
    exact (eq _ _).mpr ⟨si,ui,fun x h => b _ (a _ h)⟩
  · intro s t si ti
    obtain ⟨r,rr,sr,tr⟩ := actual_distinct_seed_merge ((ii _).mp si) ((ii _).mp ti).1
    have ri := (ii _).mpr rr
    exact ⟨r,ri,(eq _ _).mpr ⟨si,ri,sr⟩,(eq _ _).mpr ⟨ti,ri,tr⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
