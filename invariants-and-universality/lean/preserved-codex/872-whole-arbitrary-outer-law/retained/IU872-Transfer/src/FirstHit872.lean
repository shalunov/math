import Outer872
import Index872
import Flatten872

/-!
The no-free-ultrafilter game, inside the structure. At each threshold k,
look at which player first reaches k. For either putative winning strategy
we construct two coupled plays. Coupling is by a fixed point of a strictly
causal internal map. All approximants are indexed by internal naturals.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def Same (n x y : V) := ∀ i, M.E i n → ∀ v, M.App x i v ↔ M.App y i v

namespace Model
variable {M} (h : M.Model) {i j k n m x y z t f S : V}

include h

theorem predecessor (hn : M.E n M.N) :
    n = M.zero ∨ ∃ m, M.E m M.N ∧ n = M.succ m :=
  h.nat_ind (fun n => n = M.zero ∨ ∃ m, M.E m M.N ∧ n = M.succ m)
    (by zf_form) (.inl rfl) (fun m hm _ => .inr ⟨m,hm,rfl⟩) hn

theorem succ_below (hn : M.E n M.N) (hi : M.E i n) : M.E (M.succ i) (M.succ n) := by
  refine h.nat_ind (fun n => M.E i n → M.E (M.succ i) (M.succ n))
    (by zf_form) (fun e => (h.empty e).elim) ?_ hn hi
  intro n _ ih e
  rcases h.succ.mp e with e|rfl
  · exact h.succ.mpr (.inl (ih e))
  · exact h.succ.mpr (.inr rfl)

theorem compare_nat (hi : M.E i M.N) (hj : M.E j M.N) :
    M.E i j ∨ M.E j (M.succ i) := by
  have zero (a : V) (ha : M.E a M.N) : M.E M.zero (M.succ a) := by
    exact h.nat_ind (fun x => M.E M.zero (M.succ x)) (by zf_form)
      (h.succ.mpr (.inr rfl)) (fun _ _ e => h.succ.mpr (.inl e)) ha
  refine h.nat_ind (fun i => ∀ j, M.E j M.N → M.E i j ∨ M.E j (M.succ i))
    (by zf_form) ?_ ?_ hi j hj
  · intro j hj
    rcases h.succ.mp (zero j hj) with e|e
    · exact .inl e
    · exact .inr (h.succ.mpr (.inr e.symm))
  · intro i hi ih j hj
    rcases h.predecessor hj with rfl|⟨k,hk,rfl⟩
    · exact .inr (zero _ (h.ind.2 _ hi))
    · exact (ih k hk).imp (h.succ_below hk) (h.succ_below (h.ind.2 _ hi))

theorem restrict_succ (hn : M.E n M.N) (hi : M.E i n) : M.Sub (M.succ i) n :=
  fun _ e => (h.succ.mp e).elim (fun v => (h.nat_props hn).2 _ hi _ v) (fun v => v ▸ hi)

omit h in
theorem same_cut (s : M.Same n x y) (le : M.Sub m n) : M.Same m x y :=
  fun i e => s i (le _ e)

omit h in
theorem same_join (s : M.Same n x y) (u : M.Same n y z) : M.Same n x z :=
  fun i e v => (s i e v).trans (u i e v)

omit h in
theorem same_flip (s : M.Same n x y) : M.Same n y x :=
  fun i e v => (s i e v).symm

theorem strategy_same {b : Bool} (hs : M.Strat b S)
    (hy : M.E y h.reals) (hz : M.E z h.reals) (ht : M.E t h.reals)
    (a : M.Follows b S x z) (d : M.Follows b S y t)
    (hn : M.E n M.N) (s : M.Same n x y) :
    M.Same (if b then n else M.succ n) z t := by
  let m := if b then n else M.succ n
  have hm : M.E m M.N := by cases b; exact h.ind.2 n hn; exact hn
  refine h.good_agree hs hy hz ht hm ?_ (good_sub (h.nat_props hm).1 d)
  intro i hi
  have incl : M.Sub i n := by
    have le : M.E i (M.succ n) := by
      cases b
      · exact hi
      · exact h.succ.mpr (.inl hi)
    rcases h.succ.mp le with e|rfl
    · exact (h.nat_props hn).2 _ e
    · exact fun _ e => e
  obtain ⟨v,vz,p,q,w,hp,hq,wx,st⟩ := a i ((h.nat_props hm).1 _ hi)
  have q' := pref_transfer (same_cut s incl) hq
  cases b
  · obtain ⟨u,_,uy,_⟩ := (h.space_iff.mp hy).2 i ((h.nat_props hm).1 _ hi)
    exact ⟨v,vz,p,q,u,hp,q',uy,st⟩
  · exact ⟨v,vz,p,q,w,hp,q',(s i hi w).mp wx,st⟩

theorem delayed_fixed (P : V → V → Prop) (d : M.FO (fun z : V × V => P z.1 z.2))
    (tot : ∀ x, M.E x h.reals → ∃ y, M.E y h.reals ∧ P x y)
    (step : ∀ {n x y z t}, M.E n M.N → M.E x h.reals → M.E y h.reals →
      M.E z h.reals → M.E t h.reals → P x z → P y t → M.Same n x y →
      M.Same (M.succ n) z t) :
    ∃ x, M.E x h.reals ∧ P x x := by
  obtain ⟨g,_,e⟩ := h.graph h.reals h.reals P d
  have move {n x y z t} (hn : M.E n M.N) (a : M.App g x z) (b : M.App g y t) :
      M.Same n x y → M.Same (M.succ n) z t := by
    obtain ⟨hx,hz,j⟩ := (e _ _).mp a
    obtain ⟨hy,ht,k⟩ := (e _ _).mp b
    exact step hn hx hy hz ht j k
  have ex (x) (hx : M.E x h.reals) : ∃ y, M.App g x y := by
    obtain ⟨y,hy,p⟩ := tot x hx
    exact ⟨_,(e _ _).mpr ⟨hx,hy,p⟩⟩
  have apx (n) (hn : M.E n M.N) : ∃ x z, M.App g x z ∧ M.Same n x z := by
    refine h.nat_ind (fun n => ∃ x z, M.App g x z ∧ M.Same n x z) (by unfold Same; zf_form)
      ?_ ?_ hn
    · obtain ⟨x,hx,_⟩ := h.const_stream h.ind.1
      obtain ⟨_,a⟩ := ex _ hx
      exact ⟨_,_,a,fun _ i => (h.empty i).elim⟩
    · rintro k hk ⟨x,z,a,s⟩
      obtain ⟨t,b⟩ := ex _ (((e _ _).mp a).2.1)
      exact ⟨z,t,b,move hk a b s⟩
  have agree {x y z t} (a : M.App g x z) (b : M.App g y t) (n) (hn : M.E n M.N) :
      M.Same n x z → M.Same n y t → M.Same n x y := by
    refine h.nat_ind (fun k => M.Same k x z → M.Same k y t → M.Same k x y)
      (by unfold Same; zf_form) (fun _ _ _ i => (h.empty i).elim) ?_ hn
    intro k hk ih p q
    have sub : M.Sub k (M.succ k) := fun _ i => h.succ.mpr (.inl i)
    exact same_join p (same_join (move hk a b (ih (same_cut p sub) (same_cut q sub))) (same_flip q))
  let Q := fun i v => ∃ x z, M.App g x z ∧ M.Same (M.succ i) x z ∧ M.App x i v
  have total : ∀ i, M.E i M.N → ∃ v, M.E v M.N ∧ Q i v ∧ ∀ w, M.E w M.N → Q i w → w = v := by
    intro i hi
    have hi' := h.ind.2 _ hi
    obtain ⟨x,z,a,s⟩ := apx _ hi'
    obtain ⟨v,hv,xv,un⟩ := (h.space_iff.mp (((e _ _).mp a).1)).2 i hi
    refine ⟨v,hv,⟨x,z,a,s,xv⟩,?_⟩
    rintro w _ ⟨y,t,b,u,yw⟩
    exact un w ((agree a b _ hi' s u _ (h.succ.mpr (.inr rfl)) w).mpr yw)
  obtain ⟨x,hx,j⟩ := h.function _ _ Q (by unfold Q Same; zf_form) total
  have xr := h.space_iff.mpr hx
  obtain ⟨z,a⟩ := ex _ xr
  have ⟨_,hz,p⟩ := (e _ _).mp a
  have eq : x = z := by
    apply h.fun_ext hx (h.space_iff.mp hz)
    intro i hi v xv
    obtain ⟨y,t,b,u,yv⟩ := ((j _ _).mp xv).2.2
    have s : M.Same i y x := by
      intro k hk w
      have kn := (h.nat_props hi).1 _ hk
      have le : M.Sub (M.succ k) (M.succ i) := fun _ l =>
        h.succ.mpr (.inl (h.restrict_succ hi hk _ l))
      have fy := h.space_iff.mp (((e _ _).mp b).1)
      have put (r) (yr : M.App y k r) : M.App x k r :=
        (j _ _).mpr ⟨kn,(h.app_mem fy yr).2,y,t,b,same_cut u le,yr⟩
      refine ⟨put w,?_⟩
      intro xw
      obtain ⟨r,_,yr,_⟩ := fy.2 _ kn
      exact h.app_unique hx (put r yr) xw ▸ yr
    have ie : M.E i (M.succ i) := h.succ.mpr (.inr rfl)
    exact (move hi b a s i ie v).mp ((u i ie v).mp yv)
  exact ⟨x,xr,eq.symm ▸ p⟩

theorem first_couple (hs : M.Strat false S) :
    ∃ x y t, M.E x h.reals ∧ M.E y h.reals ∧ M.E t h.reals ∧
      M.Follows false S t x ∧ M.Follows false S y t ∧
      ∀ i, M.E i M.N → ∀ v, M.App y i v ↔ M.App x (M.succ i) v := by
  obtain ⟨u,hu,eu⟩ := h.play_graph hs
  let Q := fun x y => ∀ i, M.E i M.N → ∀ v, M.App y i v ↔ M.App x (M.succ i) v
  let P := fun x z => ∃ y t, Q x y ∧ M.App u y t ∧ M.App u t z
  have tot (x) (hx : M.E x h.reals) : ∃ z, M.E z h.reals ∧ P x z := by
    have a := h.space_iff.mp hx
    obtain ⟨y,hy,j⟩ := h.function M.N M.N (fun i v => M.App x (M.succ i) v)
      (by zf_form) (fun i hi => by
        obtain ⟨v,hv,e,un⟩ := a.2 _ (h.ind.2 _ hi)
        exact ⟨v,hv,e,fun w _ => un w⟩)
    obtain ⟨t,ht,yt,_⟩ := hu.2 y (h.space_iff.mpr hy)
    obtain ⟨z,hz,tz,_⟩ := hu.2 t ht
    exact ⟨z,hz,y,t,(fun i hi v =>
      ⟨fun e => ((j _ _).mp e).2.2,fun e => (j _ _).mpr ⟨hi,(h.app_mem a e).2,e⟩⟩),yt,tz⟩
  have step : ∀ {n x x' z z'}, M.E n M.N → M.E x h.reals → M.E x' h.reals →
      M.E z h.reals → M.E z' h.reals → P x z → P x' z' → M.Same n x x' →
      M.Same (M.succ n) z z' := by
    rintro n x x' z z' hn _ _ hz hz' ⟨y,t,q,a,b⟩ ⟨y',t',q',a',b'⟩ sx
    obtain ⟨_,ht,yt⟩ := (eu _ _).mp a
    obtain ⟨hy',ht',yt'⟩ := (eu _ _).mp a'
    refine h.strategy_same hs ht' hz hz' ((eu _ _).mp b).2.2 ((eu _ _).mp b').2.2 hn ?_
    rcases h.predecessor hn with rfl|⟨m,hm,rfl⟩
    · exact fun _ e => (h.empty e).elim
    · refine h.strategy_same hs hy' ht ht' yt yt' hm ?_
      intro i hi v
      have hi' := (h.nat_props hm).1 _ hi
      exact (q i hi' v).trans ((sx _ (h.succ_below hm hi) v).trans (q' i hi' v).symm)
  obtain ⟨x,hx,y,t,q,a,b⟩ := h.delayed_fixed P (by unfold P Q; zf_form) tot step
  obtain ⟨hy,ht,yt⟩ := (eu _ _).mp a
  exact ⟨x,y,t,hx,hy,ht,((eu _ _).mp b).2.2,yt,q⟩

end Model

def Delayed (t i w : V) :=
  (i = M.zero ∧ w = M.zero) ∨ ∃ j v, M.E j M.N ∧ i = M.succ j ∧ M.App t j v ∧
    ((M.E i v ∧ w = v) ∨ (¬ M.E i v ∧ w = i))

namespace Model
variable {M} (h : M.Model) {i j k n m x y z t f S : V}
include h

theorem delay_exists (ht : M.E t h.reals) :
    ∃ z, M.E z h.reals ∧ ∀ i, M.E i M.N → ∀ v,
      M.App z i v ↔ M.E v M.N ∧ M.Delayed t i v := by
  have ft := h.space_iff.mp ht
  have tot (i) (hi : M.E i M.N) :
      ∃ v, M.E v M.N ∧ M.Delayed t i v ∧ ∀ w, M.E w M.N → M.Delayed t i w → w = v := by
    rcases h.predecessor hi with rfl|⟨j,hj,rfl⟩
    · refine ⟨_,hi,.inl ⟨rfl,rfl⟩,?_⟩
      rintro w _ (⟨_,rfl⟩ | ⟨_,_,_,e,_⟩)
      · rfl
      · exact (h.succ_ne_zero e.symm).elim
    · obtain ⟨v,hv,tv,un⟩ := ft.2 j hj
      by_cases e : M.E (M.succ j) v
      · refine ⟨v,hv,.inr ⟨j,v,hj,rfl,tv,.inl ⟨e,rfl⟩⟩,?_⟩
        rintro w _ (⟨a,_⟩ | ⟨k,u,_,a,b,c⟩)
        · exact (h.succ_ne_zero a).elim
        obtain rfl := h.succ_cancel a
        obtain rfl := un _ b
        exact (c.resolve_right (fun p => p.1 e)).2
      · refine ⟨_,hi,.inr ⟨j,v,hj,rfl,tv,.inr ⟨e,rfl⟩⟩,?_⟩
        rintro w _ (⟨a,_⟩ | ⟨k,u,_,a,b,c⟩)
        · exact (h.succ_ne_zero a).elim
        obtain rfl := h.succ_cancel a
        obtain rfl := un _ b
        exact (c.resolve_left (fun p => e p.1)).2
  obtain ⟨z,hz,d⟩ := h.function M.N M.N (M.Delayed t) (by unfold Delayed; zf_form) tot
  exact ⟨z,h.space_iff.mpr hz,fun i hi v => (d i v).trans (and_iff_right hi)⟩

theorem second_couple (hs : M.Strat true S) :
    ∃ x y t, M.E x h.reals ∧ M.E y h.reals ∧ M.E t h.reals ∧
      M.Follows true S x y ∧ M.Follows true S y t ∧
      ∀ i, M.E i M.N → ∀ v, M.App x i v → M.Delayed t i v := by
  obtain ⟨u,hu,eu⟩ := h.play_graph hs
  let Q := fun z t => ∀ i, M.E i M.N → ∀ v, M.App z i v ↔ M.E v M.N ∧ M.Delayed t i v
  let P := fun x z => ∃ y t, M.App u x y ∧ M.App u y t ∧ Q z t
  have tot (x) (hx : M.E x h.reals) : ∃ z, M.E z h.reals ∧ P x z := by
    obtain ⟨y,hy,xy,_⟩ := hu.2 x hx
    obtain ⟨t,ht,yt,_⟩ := hu.2 y hy
    obtain ⟨z,hz,q⟩ := h.delay_exists ht
    exact ⟨z,hz,y,t,xy,yt,q⟩
  have step : ∀ {n x x' z z'}, M.E n M.N → M.E x h.reals → M.E x' h.reals →
      M.E z h.reals → M.E z' h.reals → P x z → P x' z' → M.Same n x x' →
      M.Same (M.succ n) z z' := by
    rintro n x x' z z' hn _ hx' _ _ ⟨y,t,a,b,q⟩ ⟨y',t',a',b',q'⟩ sx
    obtain ⟨hy,ht,yt⟩ := (eu _ _).mp b
    obtain ⟨hy',ht',yt'⟩ := (eu _ _).mp b'
    have sy := h.strategy_same hs hx' hy hy' ((eu _ _).mp a).2.2 ((eu _ _).mp a').2.2 hn sx
    have st : M.Same n t t' := h.strategy_same hs hy' ht ht' yt yt' hn sy
    intro i hi v
    have hi' := (h.nat_props (h.ind.2 _ hn)).1 _ hi
    rw [q _ hi', q' _ hi']
    apply and_congr_right
    intro _
    have trans {r s} (e : M.Same n r s) (d : M.Delayed r i v) : M.Delayed s i v := by
      rcases d with d|⟨j,w,hj,rfl,rw,c⟩
      · exact .inl d
      have jn : M.E j n := by
        have k : M.E j (M.succ j) := h.succ.mpr (.inr rfl)
        rcases h.succ.mp hi with c|c
        · exact (h.nat_props hn).2 _ c _ k
        · exact c ▸ k
      exact .inr ⟨j,w,hj,rfl,(e _ jn w).mp rw,c⟩
    exact ⟨trans st,trans (same_flip st)⟩
  obtain ⟨x,hx,y,t,a,b,q⟩ := h.delayed_fixed P (by unfold P Q Delayed; zf_form) tot step
  obtain ⟨hy,ht,yt⟩ := (eu _ _).mp b
  exact ⟨x,y,t,hx,hy,ht,((eu _ _).mp a).2.2,yt,fun i hi v e => ((q i hi v).mp e).2⟩

end Model

def Hit (k x i : V) := ∃ v, M.App x i v ∧ M.E k (M.succ v)

def First (x y k : V) :=
  ∃ i, M.E i M.N ∧ M.Hit k x i ∧ ∀ j, M.E j i → ¬ M.Hit k y j

namespace Model
variable {M} (h : M.Model) {i j k n m x y z t f S : V}
include h

theorem first_collision (hx : M.E x h.reals) (a : M.App x M.zero n)
    (shift : ∀ i, M.E i M.N → ∀ v, M.App y i v ↔ M.App x (M.succ i) v)
    (l : M.First x t k) (r : M.First t y k) : M.E k (M.succ n) := by
  obtain ⟨i,hi,⟨v,xv,kv⟩,l⟩ := l
  obtain ⟨j,hj,w,r⟩ := r
  rcases h.compare_nat hj hi with ji|ij
  · exact (l _ ji w).elim
  rcases h.predecessor hi with rfl|⟨m,hm,rfl⟩
  · exact h.app_unique (h.space_iff.mp hx) xv a ▸ kv
  have mj : M.E m j := by
    have k : M.E m (M.succ m) := h.succ.mpr (.inr rfl)
    rcases h.succ.mp ij with c|c
    · exact (h.nat_props hj).2 _ c _ k
    · exact c ▸ k
  exact (r _ mj ⟨v,(shift m hm _).mpr xv,kv⟩).elim

theorem first_cover (hx : M.E x h.reals) (ht : M.E t h.reals)
    (d : ∀ i, M.E i M.N → ∀ v, M.App x i v → M.Delayed t i v)
    (hk : M.E k M.N) : M.First x y k ∨ M.First y t k := by
  have fx := h.space_iff.mp hx
  have reach : M.Hit k x k := by
    obtain ⟨v,_,xv,_⟩ := fx.2 k hk
    refine ⟨v,xv,h.succ.mpr ?_⟩
    rcases d _ hk _ xv with ⟨a,b⟩ | ⟨_,_,_,_,_,c⟩
    · exact .inr (a.trans b.symm)
    rcases c with ⟨a,rfl⟩ | ⟨_,rfl⟩
    · exact .inl a
    · exact .inr rfl
  obtain ⟨A,e⟩ := h.sep M.N (M.Hit k x) (by unfold Hit; zf_form)
  obtain ⟨i,ai,mi⟩ := h.foundation ⟨k,(e k).mpr ⟨hk,reach⟩⟩
  obtain ⟨hi,wi⟩ := (e i).mp ai
  by_cases r : ∃ j, M.E j i ∧ M.Hit k y j
  · obtain ⟨j,ji,wj⟩ := r
    have hj := (h.nat_props hi).1 _ ji
    refine .inr ⟨j,hj,wj,?_⟩
    rintro l lj ⟨v,tv,kv⟩
    have ll : M.E (M.succ l) i := h.restrict_succ hi ji _ (h.succ_below hj lj)
    have hl := (h.nat_props hi).1 _ ll
    obtain ⟨w,_,xw,_⟩ := fx.2 _ hl
    refine mi _ ll ((e _).mpr ⟨hl,w,xw,?_⟩)
    rcases d _ hl _ xw with ⟨bad,_⟩|⟨u,z,_,c,tz,b⟩
    · exact (h.succ_ne_zero bad).elim
    obtain rfl := h.succ_cancel c
    obtain rfl := h.app_unique (h.space_iff.mp ht) tv tz
    rcases b with ⟨_,rfl⟩|⟨nv,rfl⟩
    · exact kv
    · have vz := (h.compare_nat hl (h.app_mem (h.space_iff.mp ht) tv).2).resolve_left nv
      exact h.restrict_succ (h.ind.2 _ hl) vz _ kv
  · exact .inl ⟨i,hi,wi,fun j ji wj => r ⟨j,ji,wj⟩⟩

end Model

def WinningSet (g x y A S : V) := ∀ s, M.E s A ↔
  M.E s S ∧ ∃ k, M.App g s k ∧ M.First x y k

def Fiber (g U : V) := ∃ k, M.E k M.N ∧
  ∃ A, M.E A U ∧ ∀ s, M.E s A → M.App g s k

namespace Model
variable {M} (h : M.Model) {g U S n : V}
include h

theorem finite_fiber (u : M.Ultra S U) (fg : M.IsFun g S M.N) (hn : M.E n M.N)
    (b : ∃ A, M.E A U ∧ ∀ s, M.E s A → ∀ k, M.App g s k → M.E k n) :
    M.Fiber g U := by
  refine h.nat_ind (fun m => (∃ A, M.E A U ∧ ∀ s, M.E s A →
    ∀ k, M.App g s k → M.E k m) → M.Fiber g U) (by unfold Fiber; zf_form) ?_ ?_ hn b
  · rintro ⟨A,a,c⟩
    obtain ⟨s,sa⟩ := u.proper _ a
    obtain ⟨k,_,gk,_⟩ := fg.2 s (u.typed _ a _ sa)
    exact (h.empty (c _ sa _ gk)).elim
  · rintro m hm ih ⟨A,a,c⟩
    obtain ⟨B,e⟩ := h.sep S (fun s => M.App g s m) (by zf_form)
    rcases u.decide B (fun _ b => ((e _).mp b).1) with b|⟨C,d,j⟩
    · exact ⟨m,hm,B,b,fun s r => ((e s).mp r).2⟩
    obtain ⟨D,v,r⟩ := u.meet _ _ a d
    refine ih ⟨D,v,?_⟩
    intro s ds k gk
    obtain ⟨sa,sc⟩ := (r _).mp ds
    obtain ⟨ss,nb⟩ := (j _).mp sc
    exact (h.succ.mp (c _ sa _ gk)).resolve_right (fun e' => nb ((e _).mpr ⟨ss,e' ▸ gk⟩))

/-- For every internal map to the internal naturals, a single fiber is large.
This uses determinacy only for the represented first-hit payoff. -/
theorem large_fiber (ad : h.AD) (u : M.Ultra S U) (fg : M.IsFun g S M.N) :
    M.Fiber g U := by
  obtain ⟨W,sub,e⟩ := h.graph h.reals h.reals
    (fun x y => ∃ A, M.E A U ∧ M.WinningSet g x y A S)
    (by unfold WinningSet First Hit; zf_form)
  rcases ad W sub with ⟨a,ha,win⟩|⟨a,ha,win⟩
  · obtain ⟨x,y,t,hx,hy,ht,tx,yt,sh⟩ := h.first_couple ha
    obtain ⟨n,hn,xn,_⟩ := (h.space_iff.mp hx).2 _ h.ind.1
    obtain ⟨A,ua,l⟩ := ((e _ _).mp (win x hx t ht tx)).2.2
    obtain ⟨B,ub,r⟩ := ((e _ _).mp (win t ht y hy yt)).2.2
    obtain ⟨C,uc,c⟩ := u.meet _ _ ua ub
    refine h.finite_fiber u fg (h.ind.2 _ hn) ⟨C,uc,?_⟩
    intro s sc k gk
    obtain ⟨sa,sb⟩ := (c s).mp sc
    obtain ⟨i,gi,h1⟩ := ((l s).mp sa).2
    obtain ⟨j,gj,h2⟩ := ((r s).mp sb).2
    obtain rfl := h.app_unique fg gk gi
    obtain rfl := h.app_unique fg gk gj
    exact h.first_collision hx xn sh h1 h2
  · obtain ⟨x,y,t,hx,hy,ht,xy,yt,d⟩ := h.second_couple ha
    have bad {p q} (hp : M.E p h.reals) (hq : M.E q h.reals) (f : M.Follows true a p q) :
        ∃ B, M.E B U ∧ ∀ s, M.E s B → ∀ k, M.App g s k → ¬ M.First p q k := by
      obtain ⟨A,r⟩ := h.sep S (fun s => ∃ k, M.App g s k ∧ M.First p q k)
        (by unfold First Hit; zf_form)
      rcases u.decide A (fun _ v => ((r _).mp v).1) with v|⟨B,b,j⟩
      · exact (win p hp q hq f ((e _ _).mpr ⟨hp,hq,A,v,r⟩)).elim
      · refine ⟨B,b,?_⟩
        intro s sb k gk h1
        obtain ⟨ss,na⟩ := (j s).mp sb
        exact na ((r s).mpr ⟨ss,k,gk,h1⟩)
    obtain ⟨A,ua,l⟩ := bad hx hy xy
    obtain ⟨B,ub,r⟩ := bad hy ht yt
    obtain ⟨C,uc,c⟩ := u.meet _ _ ua ub
    obtain ⟨s,sc⟩ := u.proper _ uc
    obtain ⟨sa,sb⟩ := (c _).mp sc
    obtain ⟨k,hk,gk,_⟩ := fg.2 s (u.typed _ uc _ sc)
    exact (r s sb k gk ((h.first_cover hx ht d hk).resolve_left (l s sa k gk))).elim

/-- Jointly internal families only. Arbitrary internally countable index
sets are allowed, including the empty set. -/
theorem count_all (ad : h.AD) (u : M.Ultra S U) {I : V} (ci : M.Countable I)
    {p : M.El S → M.El I → Prop} (cp : M.Family S I p)
    (a : ∀ i, M.Mass S U (fun s => p s i)) :
    M.Mass S U (fun s => ∀ i, p s i) := by
  obtain ⟨e,fe,inj⟩ := ci
  obtain ⟨R,r⟩ := cp
  let D := fun s n => ∃ i, M.App e i n ∧ ¬ M.App R s i
  let G := fun s n => (D s n ∧ ∀ k, M.E k n → ¬ D s k) ∨
    (n = M.zero ∧ ∀ k, ¬ D s k)
  have dn (s n) (d : D s n) : M.E n M.N := by
    obtain ⟨i,b,_⟩ := d
    exact (h.app_mem fe b).2
  have total (s) (_ : M.E s S) :
      ∃ n, M.E n M.N ∧ G s n ∧ ∀ k, M.E k M.N → G s k → k = n := by
    by_cases yes : ∃ k, D s k
    · obtain ⟨k,dk⟩ := yes
      obtain ⟨L,l⟩ := h.sep M.N (D s) (by unfold D; zf_form)
      obtain ⟨n,v,mn⟩ := h.foundation ⟨k,(l k).mpr ⟨dn s k dk,dk⟩⟩
      obtain ⟨hn,nv⟩ := (l _).mp v
      have low (i) (hi : M.E i n) (di : D s i) : False :=
        mn i hi ((l i).mpr ⟨dn s i di,di⟩)
      refine ⟨n,hn,.inl ⟨nv,low⟩,?_⟩
      rintro i hi (⟨di,b⟩|⟨_,no⟩)
      · rcases h.compare_nat hn hi with ni|le
        · exact (b _ ni nv).elim
        · exact (h.succ.mp le).resolve_left (fun e => low _ e di)
      · exact (no n nv).elim
    · refine ⟨M.zero,h.ind.1,.inr ⟨rfl,fun i d => yes ⟨i,d⟩⟩,?_⟩
      rintro k _ (⟨dk,_⟩|⟨eq,_⟩)
      · exact (yes ⟨k,dk⟩).elim
      · exact eq
  obtain ⟨g,hg,j⟩ := h.function S M.N G (by unfold G D; zf_form) total
  obtain ⟨n,_,A,ua,c⟩ := h.large_fiber ad u hg
  obtain ⟨B,b⟩ := h.sep S (fun s => ∀ i, M.E i I → M.App R s i) (by zf_form)
  have rb : M.Rep S (fun s => ∀ i, p s i) B := by
    refine ⟨fun _ m => ((b _).mp m).1,fun s => ?_⟩
    exact ⟨fun m i => (r s i).mp (((b _).mp m).2 i.val i.property),
      fun m => (b _).mpr ⟨s.property,fun i hi => (r s ⟨i,hi⟩).mpr (m _)⟩⟩
  apply (h.mass_rep rb).mpr
  have good (s) (sa : M.E s A) (nd : ¬ D s n) : M.E s B := by
    have no := (((j _ _).mp (c s sa)).2.2.resolve_left (fun b => nd b.1)).2
    refine (b s).mpr ⟨u.typed _ ua _ sa,?_⟩
    intro i hi
    obtain ⟨k,_,ek,_⟩ := fe.2 i hi
    exact Classical.byContradiction fun nR => no k ⟨i,ek,nR⟩
  by_cases hit : ∃ i, M.App e i n
  · obtain ⟨i,ei⟩ := hit
    let ix : M.El I := ⟨i,(h.app_mem fe ei).1⟩
    obtain ⟨C,uc,q⟩ := a ix
    obtain ⟨D',v,w⟩ := u.meet _ _ ua uc
    refine u.mono D' B rb.1 ?_ v
    intro s t
    obtain ⟨sa,sc⟩ := (w s).mp t
    apply good s sa
    rintro ⟨l,el,nR⟩
    obtain rfl := inj _ _ _ ei el
    let sx : M.El S := ⟨s,q.1 s sc⟩
    exact nR ((r sx ix).mpr ((q.2 sx).mp sc))
  · exact u.mono A B rb.1 (fun s sa => good s sa (fun d =>
      d.elim fun i v => hit ⟨i,v.1⟩)) ua


theorem stabilize (ad : h.AD) (u : M.Ultra S U) {I : V} (ci : M.Countable I)
    {p : M.El S → M.El I → Prop} (cp : M.Family S I p) :
    ∃ t : M.El S, M.Mass S U (fun s => ∀ i, p s i ↔ p t i) := by
  let q := fun i => M.Mass S U (fun s => p s i)
  obtain ⟨A,a⟩ := h.mass_trace U cp
  have e : M.Family S I (fun s i => p s i ↔ q i) := by
    obtain ⟨R,r⟩ := cp
    obtain ⟨B,_,b⟩ := h.graph S I (fun s i => M.App R s i ↔ M.E i A) (by zf_form)
    exact ⟨B,fun s i => (b _ _).trans ((and_iff_right s.property).trans
      ((and_iff_right i.property).trans (iff_congr (r s i) (a.2 i))))⟩
  have tr := h.mass_ultra u
  have large (i) : M.Mass S U (fun s => p s i ↔ q i) := by
    have r := h.test_section cp i
    have t := h.test_section e i
    by_cases b : q i
    · exact tr.mono _ _ r t (fun _ m => iff_of_true m b) b
    · exact tr.mono _ _ (h.test_not r) t (fun _ m => iff_of_false m b)
        ((tr.decide _ r).resolve_left b)
  obtain ⟨B,b,r⟩ := h.count_all ad u ci e large
  obtain ⟨t,ht⟩ := u.proper _ b
  let x : M.El S := ⟨t,r.1 t ht⟩
  have j := (r.2 x).mp ht
  exact ⟨x,B,b,r.1,fun s => (r.2 s).trans
    (forall_congr' fun i => iff_congr Iff.rfl (j i).symm)⟩

/-- For an incidence table (for instance, output j computes input i),
stabilize both indices simultaneously, with no external enumeration. -/
theorem stabilize_rows (ad : h.AD) (u : M.Ultra S U) {I J : V}
    (ci : M.Countable I) (cj : M.Countable J) (R : V) :
    ∃ t : M.El S, M.Mass S U (fun s => ∀ i : M.El I, ∀ j : M.El J,
      M.App R s.val (M.op i.val j.val) ↔ M.App R t.val (M.op i.val j.val)) := by
  let P := fun s i => ∀ j, M.E j J → (M.App R s (M.op i j) ↔
    ∃ A, M.E A U ∧ ∀ z, M.E z A ↔ M.E z S ∧ M.App R z (M.op i j))
  obtain ⟨B,_,b⟩ := h.graph S I P (by unfold P; zf_form)
  have big : M.Mass S U (fun s => ∀ i : M.El I, P s.val i.val) := by
    refine h.count_all ad u ci ⟨B,fun s i => (b _ _).trans
      ((and_iff_right s.property).trans (and_iff_right i.property))⟩ ?_
    intro i
    let p := fun (s : M.El S) (j : M.El J) => M.App R s.val (M.op i.val j.val)
    obtain ⟨A,_,a⟩ := h.graph S J (fun s j => M.App R s (M.op i.val j)) (by zf_form)
    have cp : M.Family S J p :=
      ⟨A,fun s j => (a _ _).trans ((and_iff_right s.property).trans (and_iff_right j.property))⟩
    obtain ⟨t,C,c,r⟩ := h.stabilize ad u cj cp
    have d (j : M.El J) : p t j ↔ M.Mass S U (fun s => p s j) := by
      refine ⟨?_,?_⟩
      · intro pt
        exact (h.mass_ultra u).mono _ _ ⟨C,r⟩ (h.test_section cp j)
          (fun _ v => (v j).mpr pt) ⟨C,c,r⟩
      · rintro ⟨D,v,w⟩
        obtain ⟨E,y,l⟩ := u.meet _ _ c v
        obtain ⟨z,m⟩ := u.proper _ y
        obtain ⟨zc,zd⟩ := (l _).mp m
        let s : M.El S := ⟨z,r.1 z zc⟩
        exact ((r.2 s).mp zc j).mp ((w.2 s).mp zd)
    have eq (j : M.El J) := (d j).trans
      (mass_test (p := fun z => M.App R z (M.op i.val j.val)) (fun _ => Iff.rfl))
    refine ⟨C,c,r.1,?_⟩
    intro s
    exact (r.2 s).trans ⟨fun v j hj => (v ⟨j,hj⟩).trans (eq _),
      fun v j => (v _ j.property).trans (eq j).symm⟩
  obtain ⟨C,c,r⟩ := big
  obtain ⟨z,m⟩ := u.proper _ c
  let t : M.El S := ⟨z,r.1 z m⟩
  have tr := (r.2 t).mp m
  refine ⟨t,C,c,r.1,?_⟩
  intro s
  exact (r.2 s).trans ⟨fun v i j => (v i _ j.property).trans (tr i _ j.property).symm,
    fun v i j hj => (v i ⟨j,hj⟩).trans (tr i j hj)⟩

end Model
end IU872.ZF.Ops
