import AlephUnique16410

/-! The old and new fixed parameters are forced by the actual inclusion.
Only cardinal preservation is used for the three uncountable parameters. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable (E : GenericPair.{u})

theorem lift_empty : E.includeGround E.ground.empty = E.extension.empty := by
  apply E.extension.laws.ext
  intro x
  rw [E.membership]
  exact ⟨fun ⟨y,h,_⟩ => (E.ground.laws.empty_spec y h).elim,
    fun h => (E.extension.laws.empty_spec x h).elim⟩

theorem lift_succ (x : E.ground.obj) :
    E.includeGround (E.ground.succ x) = E.extension.succ (E.includeGround x) := by
  apply E.extension.laws.ext
  intro y
  rw [E.membership,E.extension.mem_succ]
  constructor
  · rintro ⟨b,h,rfl⟩
    rcases (E.ground.mem_succ _ _).mp h with e|e
    · exact .inl ((E.lift_mem _ _).mpr e)
    · exact .inr (congrArg _ e)
  · rintro (h|h)
    · obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp h
      exact ⟨b,(E.ground.mem_succ _ _).mpr (.inl hb),rfl⟩
    · exact ⟨x,(E.ground.mem_succ _ _).mpr (.inr rfl),h.symm⟩

theorem lift_omega : E.includeGround E.ground.omega = E.extension.omega := by
  have inc : E.extension.inductiveSet (E.includeGround E.ground.omega) := by
    constructor
    · rw [← E.lift_empty]
      exact (E.lift_mem _ _).mpr E.ground.laws.infinity.1.1
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (E.membership _ _).mp hy
      rw [← E.lift_succ]
      exact (E.lift_mem _ _).mpr (E.ground.laws.infinity.1.2 _ hx)
  have sub := E.extension.laws.infinity.2 _ inc
  rcases ord_compare E.extension.omega_ord (b := E.includeGround E.ground.omega) (by
    have tr (a) (ha : E.ground.isTrans a) : E.extension.isTrans (E.includeGround a) := by
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (E.membership _ _).mp hy
      exact (E.lift_mem _ _).mpr (ha _ hu _ hv)
    have o := E.ground.omega_ord
    refine ⟨tr _ o.1,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      exact tr _ (o.2.1 _ hu)
    · intro x y hx hy
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (E.membership _ _).mp hy
      rw [E.lift_mem,E.lift_mem]
      exact (o.2.2 _ _ hu hv).imp_left (congrArg E.includeGround)) with h|h
  · exact E.extension.laws.ext _ _ fun x => ⟨h x,sub x⟩
  obtain ⟨n,hn,e⟩ := (E.membership _ _).mp h
  rcases E.ground.pred n hn with t|⟨m,_,t⟩
  · rw [t,E.lift_empty] at e
    exact (nonempty_set E.extension.laws.infinity.1.1 e.symm).elim
  · rw [t,E.lift_succ] at e
    have low : E.extension.mem (E.includeGround m) E.extension.omega :=
      e ▸ (E.extension.mem_succ _ _).mpr (.inr rfl)
    have high := E.extension.laws.infinity.1.2 _ low
    rw [e] at high
    exact (not_self _ _ high).elim

def cards : Prop :=
  ∀ a, E.ground.Card a ↔ E.extension.Card (E.includeGround a)

theorem lift_next (h : E.cards) {a b : E.ground.obj} {x y : E.extension.obj}
    (u : E.ground.Next a b) (v : E.extension.Next x y) (e : E.includeGround a = x) :
    E.includeGround b = y := by
  subst x
  have p := (h _).mp u.1
  have q := (E.lift_mem _ _).mpr u.2.1
  rcases v.2.2 _ p q with t|t
  · exact t.symm
  obtain ⟨z,hz,rfl⟩ := (E.membership _ _).mp t
  rcases u.2.2 z ((h z).mpr v.1) ((E.lift_mem _ _).mp v.2.1) with s|s
  · exact congrArg _ s
  · exact (not_self _ _ (u.1.1.1 _ hz _ s)).elim

theorem lift_one (h : E.cards) :
    E.includeGround E.ground.omegaOne = E.extension.omegaOne :=
  E.lift_next h E.ground.laws.omegaOne_spec E.extension.laws.omegaOne_spec E.lift_omega

theorem lift_two (h : E.cards) :
    E.includeGround E.ground.omegaTwo = E.extension.omegaTwo :=
  E.lift_next h E.ground.laws.omegaTwo_spec E.extension.laws.omegaTwo_spec (E.lift_one h)

theorem lift_map {f a b : E.ground.obj} (h : E.ground.Map f a b) :
    E.extension.Map (E.includeGround f) (E.includeGround a) (E.includeGround b) ∧
      ∀ i, E.ground.mem i a →
        E.extension.app (E.includeGround f) (E.includeGround i) = E.includeGround (E.ground.app f i) := by
  have app (i) (hi : E.ground.mem i a) :
      E.extension.app (E.includeGround f) (E.includeGround i) = E.includeGround (E.ground.app f i) :=
    E.extension.laws.application _ _ _ ((E.lift_atPair _ _ _).mpr (h.2 _ hi).2)
      fun _ t => (E.lift_unique h t).symm
  refine ⟨⟨?_,?_⟩,app⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (E.membership _ _).mp ht
    obtain ⟨i,hi,e⟩ := h.1 _ hx
    refine ⟨_,(E.lift_mem _ _).mpr hi,?_⟩
    rw [e,E.lift_ordered,app i hi]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (E.membership _ _).mp hx
    rw [app i hi]
    exact ⟨(E.lift_mem _ _).mpr (h.2 _ hi).1,(E.lift_atPair _ _ _).mpr (h.2 _ hi).2⟩

theorem lift_K_card (h : E.cards) : E.includeGround E.ground.K = E.extension.K := by
  have inf (a) : E.ground.InfiniteCard a ↔ E.extension.InfiniteCard (E.includeGround a) := by
    unfold Sets.InfiniteCard
    rw [←E.lift_omega,←h,E.lift_mem]
    exact and_congr_right fun _ => or_congr ⟨congrArg _,E.injective _ _⟩ Iff.rfl
  obtain ⟨k,f,p,m,s⟩ := E.ground.laws.K_spec
  obtain ⟨q,app⟩ := E.lift_map p
  refine aleph_unique E.extension.laws.omegaOne_spec.1.1 ?_ E.extension.laws.K_spec
  rw [← E.lift_one h]
  refine ⟨(inf _).mp k,E.includeGround f,q,?_,?_⟩
  · intro i j hi hj
    obtain ⟨a,ha,rfl⟩ := (E.membership _ _).mp hi
    obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp hj
    rw [app a ha,app b hb,E.lift_mem,E.lift_mem]
    exact m a b ha hb
  · intro c
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨a,ha,rfl⟩ := (E.membership _ _).mp u
      obtain ⟨j,hj,e⟩ := (s _).mp ⟨ha,(inf _).mpr v⟩
      exact ⟨_,(E.lift_mem _ _).mpr hj,(app j hj).trans (congrArg _ e)⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (E.membership _ _).mp hx
      rw [app _ hj]
      obtain ⟨u,v⟩ := (s _).mpr ⟨_,hj,rfl⟩
      exact ⟨(E.lift_mem _ _).mpr u,(inf _).mp v⟩

theorem preserve_of_invariants (h : E.cards)
    (ord : ∀ α, E.extension.Ordinal α → ∃ β, E.ground.Ordinal β ∧ E.includeGround β = α)
    (cof : ∀ a k, E.ground.Ordinal k → (E.ground.Cofinality a k ↔
      E.extension.Cofinality (E.includeGround a) (E.includeGround k))) : E.Preserves :=
  ⟨E.lift_omega,E.lift_one h,E.lift_two h,E.lift_K_card h,h,ord,cof⟩

end IU16410.GenericPair
