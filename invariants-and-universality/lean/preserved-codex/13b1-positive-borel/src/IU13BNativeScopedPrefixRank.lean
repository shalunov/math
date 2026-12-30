import IU13BNativeScopedTaggedPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}} {θ W : V.obj}

/- The hypothesis h is the body of IU13B1.Large.levels V θ W
(IU13B1Elementary). It is expanded here to keep this rank calculation
independent of the upper game and extender development. -/
variable (o : V.Ordinal θ)
  (h : (∃ B, V.Map W (V.succ θ) B) ∧
    ∀ a, V.mem a (V.succ θ) → ∀ x,
      V.mem x (V.app W a) ↔ ∃ b, V.mem b a ∧ V.sub x (V.app W b))

private theorem rank_below {a b : V.obj} (ord : V.Ordinal θ)
    (atθ : V.mem a (V.succ θ)) (ba : V.mem b a) : V.mem b (V.succ θ) := by
  apply (V.mem_succ _ _).mpr
  rcases (V.mem_succ _ _).mp atθ with lt | rfl
  · exact .inl (ord.1 _ lt _ ba)
  · exact .inl ba

include o h

private theorem rank_incl {a b : V.obj} (atθ : V.mem a (V.succ θ)) (ba : V.mem b a) :
    V.sub (V.app W b) (V.app W a) := by
  have tr : V.isTrans a := by
    rcases (V.mem_succ _ _).mp atθ with lt | rfl
    · exact o.2.1 _ lt
    · exact o.1
  intro x xb
  obtain ⟨c,cb,xs⟩ := (h.2 b (rank_below o atθ ba) x).mp xb
  exact (h.2 a atθ x).mpr ⟨c,tr _ ba _ cb,xs⟩

private theorem rank_trans {a : V.obj} (atθ : V.mem a (V.succ θ)) :
    V.isTrans (V.app W a) := by
  intro x xa y yx
  obtain ⟨b,ba,xs⟩ := (h.2 a atθ x).mp xa
  exact rank_incl o h atθ ba _ (xs _ yx)

private theorem rank_power {a : V.obj} (atθ : V.mem (V.succ a) (V.succ θ)) :
    V.app W (V.succ a) = V.power (V.app W a) := by
  have aa : V.mem a (V.succ a) := (V.mem_succ _ _).mpr (.inr rfl)
  apply V.laws.ext
  intro x
  rw [h.2 _ atθ,V.laws.power_spec]
  constructor
  · rintro ⟨b,ba,sub⟩
    rcases (V.mem_succ _ _).mp ba with lt | rfl
    · exact fun _ y => rank_incl o h (rank_below o atθ aa) lt _ (sub _ y)
    · exact sub
  · exact fun sub => ⟨a,aa,sub⟩

private theorem rank_contains_smaller {a : V.obj} (atθ : V.mem a (V.succ θ)) :
    V.sub a (V.app W a) := by
  obtain ⟨D,cut⟩ := V.cut (V.succ θ) (V.env W)
    (fun s => ∃ L, V.atPair (s 1) (s 0) L ∧ ¬ ∀ x, V.mem x (s 0) → V.mem x L)
    (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ θ) ∧
    ∃ L, V.atPair W i L ∧ ¬ V.sub i L at cut
  obtain ⟨_,wm⟩ := h.1
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,bd,min⟩ := V.laws.foundation D
    (nonempty_set ((cut _).mpr ⟨atθ,_,(wm.2 _ atθ).2,bad⟩))
  obtain ⟨bt,L,bl,no⟩ := (cut b).mp bd
  rw [← map_at wm bl] at no
  apply no
  intro x xb
  have xt := rank_below o bt xb
  refine (h.2 _ bt _).mpr ⟨x,xb,?_⟩
  apply Classical.byContradiction
  intro fail
  exact min _ xb ((cut x).mpr ⟨xt,_,(wm.2 _ xt).2,fail⟩)

private theorem rank_omits_self {a : V.obj} (atθ : V.mem a (V.succ θ)) :
    ¬ V.mem a (V.app W a) := by
  intro bad
  obtain ⟨D,cut⟩ := V.cut (V.succ θ) (V.env W)
    (fun s => ∃ L, V.atPair (s 1) (s 0) L ∧ V.mem (s 0) L)
    (by sets16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ θ) ∧
    ∃ L, V.atPair W i L ∧ V.mem i L at cut
  obtain ⟨_,wm⟩ := h.1
  obtain ⟨b,bd,min⟩ := V.laws.foundation D
    (nonempty_set ((cut _).mpr ⟨atθ,_,(wm.2 _ atθ).2,bad⟩))
  obtain ⟨bt,L,bl,inL⟩ := (cut b).mp bd
  rw [← map_at wm bl] at inL
  obtain ⟨c,cb,sub⟩ := (h.2 _ bt _).mp inL
  have ct := rank_below o bt cb
  exact min _ cb ((cut c).mpr ⟨ct,_,(wm.2 _ ct).2,sub _ cb⟩)

/-- The final ordinal slot prevents using the full assignment graph
as a free parameter of a formula interpreted in V_(β+1). -/
theorem native_full_assignment_outside_moving_scope
    {β q g : V.obj} (bt : V.mem (V.succ β) (V.succ θ)) (last : V.atPair g q β) :
    ¬ V.mem g (V.app W (V.succ β)) := by
  have bl := rank_below o bt ((V.mem_succ β β).mpr (.inr rfl))
  rw [rank_power o h bt]
  exact native_external_graph_not_scoped (rank_trans o h bl) (rank_omits_self o h bl) last

/-- The literal padded graph fits precisely when every retained pair
does. The hypothesis ω + 2 < β is available below every inaccessible δ
with δ < β, regardless of whether β is a limit or a successor. -/
theorem native_scoped_padded_prefix_iff
    {β q g a : V.obj} (bt : V.mem (V.succ β) (V.succ θ))
    (wb : V.mem (V.succ (V.succ V.omega)) β)
    (gm : V.Map g V.omega (V.app W (V.succ β)))
    (cut : NativePaddedDcpPrefix V (V.app W β) V.omega V.empty q g a) :
    V.mem a (V.app W (V.succ β)) ↔
      ∀ i, V.mem i q → V.mem (V.ordered i (V.app g i)) (V.app W β) := by
  have bl := rank_below o bt ((V.mem_succ β β).mpr (.inr rfl))
  have w2 := rank_below o bl wb
  have w1 := rank_below o w2 ((V.mem_succ (V.succ V.omega) (V.succ V.omega)).mpr (.inr rfl))
  have wt := rank_below o w1 ((V.mem_succ V.omega V.omega).mpr (.inr rfl))
  have nat := rank_contains_smaller o h wt
  rw [rank_power o h bt]
  apply native_padded_dcp_graph_rank_iff gm cut
  intro i iw
  apply rank_incl o h bl wb
  have pair (x) (xw : V.mem x V.omega) :
      V.mem (V.pair i x) (V.app W (V.succ V.omega)) := by
    rw [rank_power o h w1,V.laws.power_spec]
    intro y hy
    rcases (V.laws.pair_spec _ _ _).mp hy with rfl | rfl
    · exact nat _ iw
    · exact nat _ xw
  rw [rank_power o h w2,V.laws.power_spec]
  intro y hy
  rcases (V.laws.pair_spec _ _ _).mp hy with rfl | rfl
  · exact pair _ iw
  · exact pair _ V.laws.infinity.1.1

/-- A successor counterexample to the blanket closure of V_β under
retaining a coordinate. Take β = ξ + 1 and value ξ. -/
theorem native_successor_prefix_obstruction
    {ξ : V.obj} (st : V.mem (V.succ ξ) (V.succ θ)) (n : V.obj) :
    V.mem ξ (V.app W (V.succ ξ)) ∧ ¬ V.mem (V.ordered n ξ) (V.app W (V.succ ξ)) := by
  have xt := rank_below o st ((V.mem_succ ξ ξ).mpr (.inr rfl))
  rw [rank_power o h st]
  exact native_successor_slot_rank_obstruction (rank_trans o h xt)
    (rank_contains_smaller o h xt) (rank_omits_self o h xt) n

private theorem rank_omega_tag_pairs (wt : V.mem V.omega (V.succ θ)) :
    ∀ u v, V.mem u (V.app W V.omega) → V.mem v (V.app W V.omega) →
      V.mem (V.ordered u v) (V.app W V.omega) := by
  intro u v uw vw
  have bound (x : V.obj) (xw : V.mem x (V.app W V.omega)) :
      ∃ m, V.mem m V.omega ∧ V.mem x (V.app W m) := by
    obtain ⟨n,nw,sub⟩ := (h.2 _ wt _).mp xw
    have sn := V.laws.infinity.1.2 _ nw
    exact ⟨_,sn,(h.2 _ (rank_below o wt sn) _).mpr
      ⟨n,(V.mem_succ n n).mpr (.inr rfl),sub⟩⟩
  obtain ⟨a,aw,ua⟩ := bound _ uw
  obtain ⟨b,bw,vb⟩ := bound _ vw
  obtain ⟨m,mw,um,vm⟩ : ∃ m, V.mem m V.omega ∧ V.mem u (V.app W m) ∧ V.mem v (V.app W m) := by
    rcases V.omega_ord.2.2 _ _ aw bw with eq | ab | ba
    · exact ⟨b,bw,eq ▸ ua,vb⟩
    · exact ⟨b,bw,rank_incl o h (rank_below o wt bw) ab _ ua,vb⟩
    · exact ⟨a,aw,ua,rank_incl o h (rank_below o wt aw) ba _ vb⟩
  have m1 := V.laws.infinity.1.2 _ mw
  have m2 := V.laws.infinity.1.2 _ m1
  have pair (z) (zm : V.mem z (V.app W m)) :
      V.mem (V.pair u z) (V.app W (V.succ m)) := by
    rw [rank_power o h (rank_below o wt m1),V.laws.power_spec]
    intro y hy
    rcases (V.laws.pair_spec _ _ _).mp hy with rfl | rfl
    · exact um
    · exact zm
  apply rank_incl o h wt m2
  rw [rank_power o h (rank_below o wt m2),V.laws.power_spec]
  intro y hy
  rcases (V.laws.pair_spec _ _ _).mp hy with rfl | rfl
  · exact pair _ um
  · exact pair _ vm

/-- At a moving successor β = ξ+1, encode the retained assignment
inside V_(β+1) with an exact read at every internal index. Its
ordinary graph a is external to the quantifiers of that rank. -/
theorem native_scoped_successor_rank_prefix
    {ξ q g : V.obj}
    (bt : V.mem (V.succ (V.succ ξ)) (V.succ θ))
    (wb : V.mem V.omega (V.succ ξ)) (incl : V.sub q V.omega)
    (gm : V.Map g V.omega (V.app W (V.succ (V.succ ξ))))
    (kept : ∀ i, V.mem i q → V.mem (V.app g i) (V.app W (V.succ ξ))) :
    ∃ a t, NativePaddedDcpPrefix V (V.app W (V.succ ξ)) V.omega V.empty q g a ∧
      V.mem t (V.app W (V.succ (V.succ ξ))) ∧
      (∀ p, V.mem p t → ∃ i x, V.mem i V.omega ∧ V.mem x (V.app W (V.succ ξ)) ∧
        V.atPair a i x ∧ NativeTaggedSlot V (V.app W V.omega) V.empty V.one i x p) ∧
      ∀ i x, V.mem i V.omega → V.mem x (V.app W (V.succ ξ)) →
        ((V.mem i q ∧ V.atPair g i x) ∨ (¬ V.mem i q ∧ x = V.empty) ↔
          ∃ p, V.mem p t ∧ NativeTaggedSlot V (V.app W V.omega) V.empty V.one i x p) := by
  have bb := (V.mem_succ (V.succ ξ) (V.succ ξ)).mpr (.inr rfl)
  have st := rank_below o bt bb
  have xt := rank_below o st ((V.mem_succ ξ ξ).mpr (.inr rfl))
  have wt := rank_below o st wb
  have nat := rank_contains_smaller o h wt
  have sx : V.sub (V.app W V.omega) (V.app W ξ) := by
    rcases (V.mem_succ _ _).mp wb with lt | eq
    · exact rank_incl o h xt lt
    · rw [eq]
      exact fun _ x => x
  have zero := rank_incl o h st wb _ (nat _ V.laws.infinity.1.1)
  obtain ⟨a,cut,prior,_⟩ := native_moving_dcp_assignment incl gm zero
    (rank_incl o h bt bb _ zero) kept
  have am := cut.1
  rw [rank_power o h st] at am
  obtain ⟨t,tu,read,exactRead⟩ :=
    native_scoped_successor_assignment nat sx (rank_omega_tag_pairs o h wt) am
  refine ⟨a,t,cut,?_,?_,?_⟩
  · rw [rank_power o h bt,rank_power o h st]
    exact tu
  · rw [rank_power o h st]
    exact read
  · intro i x iw xx
    rw [rank_power o h st] at xx
    refine Iff.trans ?_ (exactRead i x iw xx)
    by_cases iq : V.mem i q
    · rw [prior _ iq]
      constructor
      · exact fun h' => h'.elim (fun j => (map_at gm j.2).symm) (fun j => (j.1 iq).elim)
      · exact fun e => .inl ⟨iq,e.symm ▸ (gm.2 _ iw).2⟩
    · rw [map_at cut.1 (cut.2.2 _ iw iq)]
      exact ⟨fun h' => h'.elim (fun j => (iq j.1).elim) And.right,fun e => .inr ⟨iq,e⟩⟩


/-- Uniformly over every β above ω. Construct the code by separation
on a larger set, then lower the rank of each tag separately. The
bound can depend on the retained value, so no cofinality hypothesis
on β and no simultaneous bound for the whole graph are necessary. -/
theorem native_scoped_moving_rank_tags
    {β a : V.obj} (bt : V.mem (V.succ β) (V.succ θ)) (wb : V.mem V.omega β)
    (am : V.Map a V.omega (V.app W β)) :
    ∃ t, V.mem t (V.app W (V.succ β)) ∧
      ∀ i x, V.mem i V.omega → V.mem x (V.app W β) →
        (x = V.app a i ↔ ∃ p, V.mem p t ∧
          NativeTaggedSlot V (V.app W V.omega) V.empty V.one i x p) := by
  have bb := (V.mem_succ β β).mpr (.inr rfl)
  have bl := rank_below o bt bb
  have wt := rank_below o bl wb
  have nat := rank_contains_smaller o h wt
  have pairs := rank_omega_tag_pairs o h wt
  have zero := nat _ V.laws.infinity.1.1
  have one : V.mem V.one (V.app W V.omega) := nat _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have toPower (x) (xl : V.mem x (V.app W β)) : V.mem x (V.power (V.app W β)) :=
    (V.laws.power_spec _ _).mpr (rank_trans o h bl _ xl)
  have bigger : V.Map a V.omega (V.power (V.app W β)) :=
    ⟨am.1, fun _ iw => ⟨toPower _ (am.2 _ iw).1,(am.2 _ iw).2⟩⟩
  obtain ⟨t,_,tags,read⟩ := native_scoped_successor_assignment nat (rank_incl o h bl wb) pairs bigger
  refine ⟨t,?_,fun i x iw xl => read i x iw (toPower _ xl)⟩
  rw [rank_power o h bt,V.laws.power_spec]
  intro p pt
  obtain ⟨i,x,iw,_,ax,tag⟩ := tags _ pt
  have xl := (pair_domain am ax).2
  obtain ⟨d,db,xd⟩ := (h.2 _ bl x).mp xl
  have ob : V.Ordinal β := by
    rcases (V.mem_succ _ _).mp bl with lt | rfl
    · exact ⟨o.2.1 _ lt, fun _ h' => o.2.1 _ (o.1 _ lt _ h'),
        fun _ _ h' h'' => o.2.2 _ _ (o.1 _ lt _ h') (o.1 _ lt _ h'')⟩
    · exact o
  obtain ⟨m,mb,small,xm⟩ : ∃ m, V.mem m β ∧
      V.sub (V.app W V.omega) (V.app W m) ∧ V.sub x (V.app W m) := by
    rcases ob.2.2 _ _ db wb with eq | lt | gt
    · exact ⟨V.omega,wb,fun _ e => e,eq ▸ xd⟩
    · exact ⟨V.omega,wb,fun _ e => e,fun _ e => rank_incl o h wt lt _ (xd _ e)⟩
    · exact ⟨d,db,rank_incl o h (rank_below o bl db) gt,xd⟩
  apply (h.2 _ bl _).mpr
  refine ⟨m,mb,?_⟩
  intro y yp
  rcases (tag _).mp yp with raw | rfl | ⟨z,_,zs,rfl⟩
  · exact xm _ raw.1
  · exact small _ (pairs _ _ (nat _ iw) zero)
  · exact small _ (pairs _ _ zs one)

/-- All parameters needed by the bounded decoder actually fit. -/
theorem native_moving_scope_bounds {β : V.obj}
    (bt : V.mem (V.succ β) (V.succ θ)) (wb : V.mem V.omega β) :
    let U := V.app W (V.succ β)
    V.isTrans U ∧ V.sub (V.app W β) U ∧ V.mem (V.app W V.omega) U ∧
      V.sub V.omega (V.app W β) := by
  intro U
  have bb := (V.mem_succ β β).mpr (.inr rfl)
  have bl := rank_below o bt bb
  have wt := rank_below o bl wb
  exact ⟨rank_trans o h bt,rank_incl o h bt bb,
    (h.2 _ bt _).mpr ⟨V.omega,(V.mem_succ _ _).mpr (.inl wb),fun _ u => u⟩,
    fun _ iw => rank_incl o h bl wb _ (rank_contains_smaller o h wt _ iw)⟩

end IU13B1.RankClock
