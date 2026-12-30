import RelayFiniteDirectedStockNative
import RelayGStarAppendNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def RangeSeen (M : ZFCModel.{0}) (s x : M.obj) := ∃ i, M.atPair s i x

def FiniteSeedDomain (M : ZFCModel.{0}) (A f : M.obj) :=
  ∃ n, M.mem n M.omega ∧ LevyGraph M f n A

theorem actual_finite_seed_merge {A f g : M.obj}
    (fm : FiniteSeedDomain M A f) (gm : FiniteSeedDomain M A g) :
    ∃ r, FiniteSeedDomain M A r ∧
      (∀ x, RangeSeen M f x → RangeSeen M r x) ∧
      (∀ x, RangeSeen M g x → RangeSeen M r x) := by
  obtain ⟨n,nw,fn⟩ := fm
  obtain ⟨m,mw,gn⟩ := gm
  let P := fun q : Nat → M.obj =>
    StageLE M (q 0) (q 1) →
    ∃ k r, M.mem k (q 2) ∧ LevyGraph M r k (q 3) ∧
      (∀ x, RangeSeen M (q 4) x → RangeSeen M r x) ∧
      (∀ j x, M.mem j (q 0) → M.atPair (q 5) j x → RangeSeen M r x)
  have form : M.D P := by unfold P StageLE LevyGraph RangeSeen; sets16410
  have h := M.induct (push m (push M.omega (push A (push f (M.env g))))) P form ?_ ?_ m mw
  obtain ⟨k,r,kw,kr,rF,rG⟩ := h (.inl rfl)
  exact ⟨r,⟨k,kw,kr⟩,rF,fun x ⟨j,jx⟩ => rG _ _ (pair_domain gn.map jx).1 jx⟩
  · intro _
    exact ⟨n,f,nw,fn,fun _ h => h,fun j _ e _ => (M.laws.empty_spec j e).elim⟩
  · intro j jw ih le
    change StageLE M (M.succ j) m at le
    have jm : M.mem j m := le.elim (fun eq => eq ▸ at_top _ _)
      (fun lt => (ord_mem M.omega_ord mw).1 _ lt _ (at_top _ _))
    obtain ⟨k,r,kw,kr,rF,rG⟩ := ih (show StageLE M j m from .inr jm)
    obtain ⟨t,tm,tk,ext⟩ := gstar_append kr.map (gn.map.2 _ jm).1
    have carry x (h : RangeSeen M r x) : RangeSeen M t x := by
      obtain ⟨i,ix⟩ := h
      have ik := (pair_domain kr.map ix).1
      have old := tm.2 _ ((M.mem_succ _ _).mpr (.inl ik))
      rw [ext _ ik,map_at kr.map ix] at old
      exact ⟨i,old.2⟩
    refine ⟨_,t,M.laws.infinity.1.2 _ kw,LevyGraph.of_map tm,fun x e => carry _ (rF _ e),?_⟩
    intro l x lj lx
    change M.mem l (M.succ j) at lj
    rcases (M.mem_succ _ _).mp lj with lt|rfl
    · exact carry _ (rG _ _ lt lx)
    · have p := (tm.2 _ (at_top _ _)).2
      rw [tk,map_at gn.map lx] at p
      exact ⟨k,p⟩

theorem actual_directed_short_support_stock (A : M.obj) :
    ∃ I R, CodedDirected M I R ∧
      (∀ s, M.mem s I ↔ FiniteSeedDomain M A s) ∧
      ∀ s t, M.atPair R s t ↔ M.mem s I ∧ M.mem t I ∧
        ∀ x, RangeSeen M s x → RangeSeen M t x := by
  obtain ⟨P,p⟩ := M.cartesian M.omega A
  obtain ⟨I,i⟩ := M.cut (M.power P) (push M.omega (M.env A))
    (fun q => ∃ n, M.mem n (q 1) ∧ LevyGraph M (q 0) n (q 2))
    (by unfold LevyGraph; sets16410)
  change ∀ s, M.mem s I ↔ M.mem s (M.power P) ∧ FiniteSeedDomain M A s at i
  have ii s : M.mem s I ↔ FiniteSeedDomain M A s := by
    refine (i _).trans ⟨And.right,?_⟩
    rintro ⟨n,nw,gn⟩
    refine ⟨(M.laws.power_spec _ _).mpr ?_,n,nw,gn⟩
    intro z zs
    obtain ⟨j,a,jn,aa,rfl⟩ := gn.1 _ zs
    exact (p _).mpr ⟨j,a,M.omega_ord.1 _ nw _ jn,aa,rfl⟩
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
    obtain ⟨r,rr,sr,tr⟩ := actual_finite_seed_merge ((ii _).mp si) ((ii _).mp ti)
    have ri := (ii _).mpr rr
    exact ⟨r,ri,(eq _ _).mpr ⟨si,ri,sr⟩,(eq _ _).mpr ⟨ti,ri,tr⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
