import IU622Aggregate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem enlarge {f a b c : M.obj} (h : M.Map f a b) (k : M.sub b c) :
    M.Map f a c := ⟨h.1,fun _ hx => ⟨k _ (h.2 _ hx).1,(h.2 _ hx).2⟩⟩

theorem empty_map (Z : ZF M) (b : M.obj) : M.Map M.empty M.empty b :=
  ⟨fun _ h => (Z.empty _ h).elim, fun _ h => (Z.empty _ h).elim⟩

/-- Add a single graph pair inside the model. -/
theorem extend (Z : ZF M) {a b f y : M.obj} (h : M.Map f a b) (hy : M.mem y b) :
    ∃ g, M.Map g (M.succ a) b ∧ M.sub f g ∧ M.atPair g a y := by
  let r := M.ordered a y
  let g := M.sUnion (M.pair f (M.singleton r))
  have eq : ∀ p, M.mem p g ↔ M.mem p f ∨ p = r := by
    intro p
    constructor
    · intro hp
      obtain ⟨z,hz,w⟩ := (Z.union _ _).mp hp
      rcases (Z.pair _ _ _).mp hz with rfl|rfl
      · exact .inl w
      · exact .inr (((Z.pair _ _ _).mp w).elim id id)
    · rintro (hp|rfl)
      · exact (Z.union _ _).mpr ⟨_,(Z.pair _ _ _).mpr (.inl rfl),hp⟩
      · exact (Z.union _ _).mpr ⟨_,(Z.pair _ _ _).mpr (.inr rfl),(Z.pair _ _ _).mpr (.inl rfl)⟩
  have sub : M.sub f g := fun p hp => (eq _).mpr (.inl hp)
  have here : M.atPair g a y := (eq _).mpr (.inr rfl)
  refine ⟨g,(graph_iff Z _ _ _).mp ⟨?_,?_⟩,sub,here⟩
  · intro p hp
    rcases (eq _).mp hp with k|rfl
    · obtain ⟨x,hx,rfl⟩ := h.1 _ k
      exact ⟨_,_,(mem_succ Z _ _).mpr (.inl hx),rfl⟩
    · exact ⟨_,_,(mem_succ Z _ _).mpr (.inr rfl),rfl⟩
  · intro x hx
    rcases (mem_succ Z _ _).mp hx with hx'|rfl
    · refine ⟨_,(h.2 _ hx').1,sub _ (h.2 _ hx').2,?_⟩
      intro z hz
      rcases (eq _).mp hz with k|k
      · exact (value Z h k).2
      · have t := (ord_inj Z k).1
        subst x
        exact (not_mem_self Z _ hx').elim
    · refine ⟨_,hy,here,?_⟩
      intro z hz
      rcases (eq _).mp hz with k|k
      · exact (not_mem_self Z _ (value Z h k).1).elim
      · exact (ord_inj Z k).2

def OneOne (M : Sets) (x : M.obj) : Prop :=
  ∀ j k w, M.atPair x j w → M.atPair x k w → j = k

theorem inj_iff (Z : ZF M) {x a b : M.obj} (h : M.Map x a b) :
    OneOne M x ↔ M.InjOn x a := by
  constructor
  · intro o j k hj hk eq
    exact o j k _ (h.2 _ hj).2 (by rw [eq]; exact (h.2 _ hk).2)
  · intro i j k w p q
    obtain ⟨hj,r⟩ := value Z h p
    obtain ⟨hk,s⟩ := value Z h q
    exact i _ _ hj hk (r.symm.trans s)

def Pattern (M : Sets) (E C κ ω P d k : M.obj) : Prop :=
  ∃ m a t x, M.mem m ω ∧ M.Map a k κ ∧ M.Map t k m ∧ M.Onto t k m ∧
    M.Map x m P ∧ OneOne M x ∧ Realizes M E C k a t x d

variable {e : Env M A} {x E C κ o P d k : A → M.obj}

theorem V.oneOne (Z : ZF M) (hx : V e x) : D e (fun v => OneOne M (x v)) := by
  unfold OneOne
  apply D.all
  apply D.all
  apply D.all
  have j := (last e).up.up
  have l := (last e.up).up
  have w := last e.up.up
  exact (V.atPair Z hx.up.up.up j w).imp ((V.atPair Z hx.up.up.up l w).imp (j.eq l))

theorem V.pattern (Z : ZF M) (hE : V e E) (hC : V e C) (hκ : V e κ) (ho : V e o)
    (hp : V e P) (hd : V e d) (hk : V e k) :
    D e (fun v => Pattern M (E v) (C v) (κ v) (o v) (P v) (d v) (k v)) := by
  unfold Pattern
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  have m := (last e).up.up.up
  have a := (last e.up).up.up
  have t := (last e.up.up).up
  have r := last e.up.up.up
  apply D.and (m.mem ho.up.up.up.up)
  apply D.and (V.map Z a hk.up.up.up.up hκ.up.up.up.up)
  have h := (V.onto Z t hk.up.up.up.up m).and
    ((V.map Z r m hp.up.up.up.up).and ((V.oneOne Z r).and
      (V.realizes Z hE.up.up.up.up hC.up.up.up.up hk.up.up.up.up a t r hd.up.up.up.up)))
  exact h.congr fun _ => ⟨fun ⟨⟨l,z⟩,b⟩ => ⟨l,z,b⟩,fun ⟨l,z,b⟩ => ⟨⟨l,z⟩,b⟩⟩

/-- Grow an injective internal list and its repetition surjection. If r
already occurs, only the surjection grows. -/
theorem new_position (Z : ZF M) {m k P x t r : M.obj} (hm : M.mem m M.omega)
    (hx : M.Map x m P) (ox : OneOne M x) (ht : M.Map t k m) (onto : M.Onto t k m)
    (hr : M.mem r P) :
    ∃ l u v j, M.mem l M.omega ∧ M.Map u (M.succ k) l ∧ M.Onto u (M.succ k) l ∧
      M.Map v l P ∧ OneOne M v ∧ M.sub t u ∧ M.sub x v ∧ M.atPair u k j ∧ M.atPair v j r := by
  by_cases exists_r : ∃ j, M.atPair x j r
  · obtain ⟨j,hj⟩ := exists_r
    obtain ⟨u,hu,sub,last'⟩ := extend Z ht (value Z hx hj).1
    refine ⟨m,u,x,j,hm,hu,?_,hx,ox,sub,fun _ h => h,last',hj⟩
    intro i hi
    obtain ⟨p,hp,h⟩ := onto i hi
    exact ⟨p,(mem_succ Z _ _).mpr (.inl hp),(value Z hu (sub _ (ht.2 _ hp).2)).2.symm.trans h⟩
  · have grow : M.sub m (M.succ m) := fun _ h => (mem_succ Z _ _).mpr (.inl h)
    obtain ⟨u,hu,sub,hk⟩ := extend Z (enlarge ht grow) ((mem_succ Z _ _).mpr (.inr rfl))
    obtain ⟨v,hv,sv,hr'⟩ := extend Z hx hr
    refine ⟨_,u,v,m,Z.infinity.1.2 _ hm,hu,?_,hv,?_,sub,sv,hk,hr'⟩
    · intro i hi
      rcases (mem_succ Z _ _).mp hi with g|rfl
      · obtain ⟨p,hp,h⟩ := onto _ g
        exact ⟨p,(mem_succ Z _ _).mpr (.inl hp),(value Z hu (sub _ (ht.2 _ hp).2)).2.symm.trans h⟩
      · exact ⟨_,(mem_succ Z _ _).mpr (.inr rfl),(value Z hu hk).2.symm⟩
    · intro i j w p q
      have split : ∀ z, M.atPair v z w → M.atPair x z w ∨ (z = m ∧ w = r) := by
        intro z hz
        obtain ⟨h,eq⟩ := value Z hv hz
        rcases (mem_succ Z _ _).mp h with g|rfl
        · have l := (value Z hv (sv _ (hx.2 _ g).2)).2
          rw [eq,← l]; exact .inl (hx.2 _ g).2
        · exact .inr ⟨rfl,eq.trans (value Z hv hr').2.symm⟩
      rcases split i p with a|⟨a,b⟩ <;> rcases split j q with c|⟨c,d⟩
      · exact ox i j _ a c
      · exact (exists_r ⟨i,d ▸ a⟩).elim
      · exact (exists_r ⟨j,b ▸ c⟩).elim
      · exact a.trans c.symm

theorem finite_witnesses (Z : ZF M) {E C κ P D' d n : M.obj} (hn : M.mem n M.omega)
    (rest : Restriction M E C κ P D') (hd : M.Map d n D') :
    Pattern M E C κ M.omega P d n := by
  let s := push E (push C (push κ (push M.omega (push P (push d (fun _ => n))))))
  have go : ∀ k, M.mem k M.omega → M.sub k n → Pattern M E C κ M.omega P d k := by
    apply nat_ind Z s (fun k => M.sub k n → Pattern M E C κ M.omega P d k)
    · exact (V.sub ⟨0,fun _ => rfl⟩ ⟨7,fun _ => rfl⟩).imp
        (V.pattern Z ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩ ⟨4,fun _ => rfl⟩
          ⟨5,fun _ => rfl⟩ ⟨6,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩)
    · exact fun _ => ⟨M.empty,M.empty,M.empty,M.empty,Z.infinity.1.1,empty_map Z _,
        empty_map Z _,fun _ h => (Z.empty _ h).elim,empty_map Z _,
        fun _ _ _ h => (Z.empty _ h).elim,fun _ h => (Z.empty _ h).elim⟩
    · intro k _ ih h
      have hk := h _ ((mem_succ Z _ k).mpr (.inr rfl))
      obtain ⟨m,a,t,x,hm,ha,ht,sur,hx,ox,spec⟩ := ih ((nat_ord Z _ hn).1 _ hk)
      obtain ⟨b,r,B,hb,hr,hB,eq⟩ := (rest _).mp (hd.2 _ hk).1
      obtain ⟨a',ha',sa,ab⟩ := extend Z ha hb
      obtain ⟨l,u,v,j,hl,hu,sur',hv,ov,su,sv,p,q⟩ := new_position Z hm hx ox ht sur hr
      refine ⟨l,a',u,v,hl,ha',hu,sur',hv,ov,?_⟩
      intro i hi
      rcases (mem_succ Z _ _).mp hi with g|rfl
      · obtain ⟨b',j',r',B',w',e₁,e₂,e₃,e₄,e₅,e₆⟩ := spec _ g
        exact ⟨b',j',r',B',w',sa _ e₁,su _ e₂,sv _ e₃,e₄,e₅,e₆⟩
      · exact ⟨b,j,r,B,_,ab,p,q,hB,eq,(hd.2 _ hk).2⟩
  exact go _ hn (fun _ h => h)

end IU622
