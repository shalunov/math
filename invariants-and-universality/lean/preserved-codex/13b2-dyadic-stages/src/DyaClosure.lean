import DyaOrder
/-! Closure for graph-coded descending sequences, including nonstandard indices. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {p q A f x y : V.obj}

theorem count_dom {U : V.obj} (sm : Count V U)
    (inc : ∀ x, Has V p x → V.mem x U) :
    ∃ a, Count V a ∧ ∀ x, V.mem x a ↔ Has V p x := by
  obtain ⟨a,h⟩ := V.cut U (V.env p) (fun s => Has V (s 1) (s 0)) (by unfold Has; int16410)
  exact ⟨a,trans (sub_bound (fun _ t => ((h _).mp t).1)) sm,
    fun x => ⟨fun t => ((h x).mp t).2,fun t => (h x).mpr ⟨inc x t,t⟩⟩⟩

theorem extend_many (h : Valid V p) (ha : V.sub A (C V)) (sm : Count V A)
    (hy : V.mem y (C V)) :
    ∃ q, Refines (first V) q p ∧ (∀ x, V.mem x A → Has V q x) ∧
      ∀ x, V.mem x A → ¬Has V p x → V.atPair q x y := by
  obtain ⟨T,hT⟩ := V.cartesian (C V) (C V)
  obtain ⟨q,hq⟩ := V.cut T (push p (push A (V.env y)))
    (fun s => V.mem (s 0) (s 1) ∨ ∃ x, V.mem x (s 2) ∧ ¬Has V (s 1) x ∧
      s 0 = V.ordered x (s 3)) (by unfold Has; int16410)
  change ∀ t, V.mem t q ↔ V.mem t T ∧ (V.mem t p ∨ ∃ x,
    V.mem x A ∧ ¬Has V p x ∧ t = V.ordered x y) at hq
  have sub : V.sub p q := fun t e => (hq _).mpr ⟨(hT t).mpr (h.1 t e),.inl e⟩
  have add (x) (hx : V.mem x A) (d : ¬Has V p x) : V.atPair q x y :=
    (hq _).mpr ⟨(hT _).mpr ⟨x,y,ha _ hx,hy,rfl⟩,.inr ⟨x,hx,d,rfl⟩⟩
  have row (x v) (t : V.atPair q x v) : V.atPair p x v ∨ (V.mem x A ∧ ¬Has V p x ∧ v = y) := by
    rcases ((hq _).mp t).2 with b|⟨i,u,d,e⟩
    · exact .inl b
    obtain ⟨rfl,l⟩ := ordered_inj (M := V) e
    exact .inr ⟨u,d,l⟩
  obtain ⟨B,sb,b⟩ := h.2.2.1
  obtain ⟨U,k,c⟩ := count_union (M := V) sb sm
  refine ⟨q,⟨⟨fun _ t => (hT _).mp ((hq _).mp t).1,?_,count_dom k ?_,
    fun i u w => sub _ (h.2.2.2 i u w)⟩,h,sub⟩,?_,add⟩
  · intro x v w e d
    rcases row _ _ e with i|i <;> rcases row _ _ d with j|j
    · exact h.2.1 _ _ _ i j
    · exact (j.2.1 ⟨_,i⟩).elim
    · exact (i.2.1 ⟨_,j⟩).elim
    · exact i.2.2.trans j.2.2.symm
  · rintro i ⟨v,hv⟩
    exact (c i).mpr ((row _ _ hv).elim (fun t => .inl ((b i).mpr ⟨_,t⟩)) (fun t => .inr t.1))
  · intro x hx
    by_cases d : Has V p x
    · obtain ⟨v,hv⟩ := d
      exact ⟨v,sub _ hv⟩
    exact ⟨_,add x hx d⟩

theorem single (h : Valid V p) (hx : V.mem x (C V)) (hy : V.mem y (C V))
    (fresh : ¬Has V p x) : ∃ q, Refines (first V) q p ∧ V.atPair q x y := by
  have eq (i) (t : V.mem i (V.singleton x)) : i = x := ((V.laws.pair_spec _ _ _).mp t).elim id id
  have sm : Count V (V.singleton x) :=
    split_count (i := x) (fun i j hi hj _ => (eq i hi).trans (eq j hj).symm)
  obtain ⟨q,r,_,t⟩ := extend_many h (fun i hi => (eq i hi).symm ▸ hx) sm hy
  exact ⟨q,r,t x ((V.laws.pair_spec _ _ _).mpr (.inl rfl)) fresh⟩

def Desc (V : ZFCModel.{0}) (f : V.obj) :=
  V.Map f V.omega (pres V).carrier ∧ ∀ n, V.mem n V.omega →
    V.sub (V.app f n) (V.app f (V.succ n))

theorem earlier (h : Desc V f) {j i : V.obj} (hj : V.mem j V.omega) (ij : V.mem i j) :
    V.sub (V.app f i) (V.app f j) := by
  let b (j : V.obj) := ∀ i p q, V.mem i j → V.atPair f i p → V.atPair f j q → V.sub p q
  have all : ∀ j, V.mem j V.omega → b j := by
    refine V.induct (V.env f) (fun s => ∀ i p q, V.mem i (s 0) → V.atPair (s 1) i p →
      V.atPair (s 1) (s 0) q → V.sub p q) (by int16410) ?_ ?_
    · exact fun i _ _ t => (V.laws.empty_spec i t).elim
    intro n hn ih
    change b n at ih
    change b (V.succ n)
    intro a p q t u v
    rw [← map_at h.1 v]
    rcases (V.mem_succ _ _).mp t with e|e
    · exact fun x r => h.2 n hn x (ih _ _ _ e u (h.1.2 _ hn).2 _ r)
    subst a
    rw [← map_at h.1 u]
    exact h.2 n hn
  exact all j hj _ _ _ ij (h.1.2 _ (V.omega_ord.1 _ hj _ ij)).2 (h.1.2 _ hj).2

theorem countably_closed (h : Desc V f) :
    ∃ q A inj, Valid V q ∧ V.Map inj A V.omega ∧ V.InjOn inj A ∧
      (∀ x, V.mem x A ↔ Has V q x) ∧
      (∀ t, V.mem t q ↔ ∃ n, V.mem n V.omega ∧ V.mem t (V.app f n)) ∧
      ∀ n, V.mem n V.omega → Refines (first V) q (V.app f n) := by
  have good (n) (hn : V.mem n V.omega) : Valid V (V.app f n) :=
    ((pres V).valid _).mp (h.1.2 _ hn).1
  obtain ⟨q,hq⟩ := V.cut (V.sUnion (pres V).carrier) (V.env f)
    (fun s => ∃ i u, V.atPair (s 1) i u ∧ V.mem (s 0) u) (by int16410)
  have row (t) : V.mem t q ↔ ∃ n, V.mem n V.omega ∧ V.mem t (V.app f n) := by
    constructor
    · intro b
      obtain ⟨_,n,u,r,m⟩ := (hq _).mp b
      change V.atPair f n u at r
      exact ⟨n,(pair_domain h.1 r).1,by rw [map_at h.1 r]; exact m⟩
    · rintro ⟨n,hn,t⟩
      exact (hq _).mpr ⟨(V.laws.union_spec _ _).mpr ⟨_,(h.1.2 _ hn).1,t⟩,n,_,(h.1.2 _ hn).2,t⟩
  obtain ⟨A,hA⟩ := V.cut (C V) (V.env q) (fun s => Has V (s 1) (s 0)) (by unfold Has; int16410)
  have dom (x) : V.mem x A ↔ Has V q x := by
    refine ⟨fun t => ((hA _).mp t).2,fun t => (hA _).mpr ⟨?_,t⟩⟩
    obtain ⟨y,e⟩ := t
    obtain ⟨n,hn,u⟩ := (row _).mp e
    exact (inputs (good n hn) u).1
  obtain ⟨r,hr⟩ := V.relate V.omega A (V.env f)
    (fun s => ∃ p, V.atPair (s 2) (s 0) p ∧ Has V p (s 1)) (by unfold Has; int16410)
  change V.Rel V.omega A r (fun n x => ∃ p, V.atPair f n p ∧ Has V p x) at hr
  have cnt : Count V A := by
    apply cover_bound (r := r) (omegaInf V) (V.refl_bound _)
    · intro x hx
      obtain ⟨y,e⟩ := (dom _).mp hx
      obtain ⟨n,hn,u⟩ := (row _).mp e
      exact ⟨n,hn,(hr.2 _ _ hn hx).mpr ⟨_,(h.1.2 _ hn).2,y,u⟩⟩
    · intro n hn B b
      obtain ⟨D,sm,d⟩ := (good _ hn).2.2.1
      refine trans (sub_bound (b := D) ?_) sm
      intro x hx
      obtain ⟨u,v⟩ := (b _).mp hx
      obtain ⟨p,t,e⟩ := (hr.2 _ _ hn u).mp v
      rw [← map_at h.1 t] at e
      exact (d _).mpr e
  have val : Valid V q := by
    refine ⟨?_,?_,⟨A,cnt,dom⟩,?_⟩
    · intro t m
      obtain ⟨n,hn,u⟩ := (row t).mp m
      exact (good _ hn).1 t u
    · intro x y v a b
      obtain ⟨n,hn,t⟩ := (row _).mp a
      obtain ⟨m,hm,s⟩ := (row _).mp b
      rcases V.omega_ord.2.2 _ _ hn hm with e|e|e
      · subst m; exact (good _ hn).2.1 _ _ _ t s
      · exact (good _ hm).2.1 _ _ _ (earlier h hm e _ t) s
      · exact (good _ hn).2.1 _ _ _ t (earlier h hn e _ s)
    · intro x u e
      have hz := V.laws.infinity.1.1
      exact (row _).mpr ⟨_,hz,(good _ hz).2.2.2 _ u e⟩
  obtain ⟨j,m,d⟩ := cnt
  exact ⟨q,A,j,val,m,d,dom,row,fun n hn => ⟨val,good _ hn,fun t u => (row _).mpr ⟨n,hn,u⟩⟩⟩

end IU13B2.Dyadic
