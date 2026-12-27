import IUBankIteration

/-! Prove the local projection laws by splicing a new beginning and the old
tail, then using internal foundation to rule out a first invalid coordinate. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {p q a x z r s T D P L : M.obj}

theorem splice_graph (gp : graphCS M p) (gz : graphCS M z) (ez : early M z a) :
    ∃ r, graphCS M r ∧ Prefix M r a z ∧
      ∀ x v, M.atPair r x v ↔ M.atPair z x v ∨ (M.atPair p x v ∧ ¬M.mem x a) := by
  let U := M.sUnion (M.pair z p)
  obtain ⟨r,hr⟩ := M.cut U (push z (push p (M.env a)))
    (fun u => M.mem (u 0) (u 1) ∨ (M.mem (u 0) (u 2) ∧
      ∃ x v, u 0 = M.ordered x v ∧ ¬M.mem x (u 3))) (by int16410)
  change ∀ t, M.mem t r ↔ M.mem t U ∧ (M.mem t z ∨
    (M.mem t p ∧ ∃ x v, t = M.ordered x v ∧ ¬M.mem x a)) at hr
  have sub : M.sub z r := fun t h => (hr t).mpr
    ⟨(M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩,.inl h⟩
  have rows (x v) : M.atPair r x v ↔ M.atPair z x v ∨ (M.atPair p x v ∧ ¬M.mem x a) := by
    constructor
    · intro h
      rcases ((hr _).mp h).2 with t|⟨t,i,w,b,e⟩
      · exact .inl t
      · exact .inr ⟨t,fun hx => e ((ordered_inj (M := M) b).1 ▸ hx)⟩
    · rintro (h|⟨h,k⟩)
      · exact sub _ h
      · exact (hr _).mpr ⟨(M.laws.union_spec _ _).mpr
          ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩,.inr ⟨h,x,v,rfl,k⟩⟩
  obtain ⟨A,ha,sm,c⟩ := gp.2.2
  obtain ⟨B,hb,sn,d⟩ := gz.2.2
  obtain ⟨S,hs,h⟩ := count_union sm sn
  refine ⟨r,⟨?_,?_,S,?_,hs,?_⟩,?_,rows⟩
  · intro t ht
    rcases ((hr _).mp ht).2 with k|k
    · exact gz.1 _ k
    · exact gp.1 _ k.1
  · intro x v w hv hw
    rcases (rows _ _).mp hv with i|i <;> rcases (rows _ _).mp hw with j|j
    · exact gz.2.1 _ _ _ i j
    · exact (j.2 (ez _ ⟨_,i⟩)).elim
    · exact (i.2 (ez _ ⟨_,j⟩)).elim
    · exact gp.2.1 _ _ _ i.1 j.1
  · exact fun x t => ((h _).mp t).elim (ha x) (hb x)
  · rintro x ⟨v,e⟩
    exact (h _).mpr (((rows _ _).mp e).elim
      (fun u => .inr (d x ⟨v,u⟩)) (fun u => .inl (c x ⟨v,u.1⟩)))
  · intro t
    constructor
    · intro t1
      obtain ⟨x,v,rfl⟩ := gz.1 _ t1
      exact ⟨sub _ t1,x,v,rfl,ez _ ⟨v,t1⟩⟩
    · rintro ⟨e,x,v,rfl,hx⟩
      exact ((rows _ _).mp e).resolve_right fun u => u.2 hx

/-- The bad-coordinate set is defined by a single first-order membership formula. -/
theorem no_bad_coordinate (it : Iteration M P L T D) (g : graphCS M r)
    (step : ∀ x v, M.mem x M.omegaTwo → M.atPair r x v →
      (∀ y w, M.atPair r y w → M.mem y x → allows M T r y w) → allows M T r x v) :
    M.mem r P := by
  refine (it.conditions _).mpr ⟨g,?_⟩
  intro x v h
  apply Classical.byContradiction
  intro no
  obtain ⟨A,ha,_,c⟩ := g.2.2
  obtain ⟨B,hB⟩ := M.cut M.omegaTwo (push r (M.env T))
    (fun u => ∃ w, M.atPair (u 1) (u 0) w ∧ ¬allows M (u 2) (u 1) (u 0) w)
    (by unfold allows Prefix; int16410)
  change ∀ i, M.mem i B ↔ M.mem i M.omegaTwo ∧ ∃ w, M.atPair r i w ∧ ¬allows M T r i w at hB
  obtain ⟨i,hi,min⟩ := M.laws.foundation _ (nonempty_set
    ((hB x).mpr ⟨ha _ (c x ⟨v,h⟩),v,h,no⟩))
  obtain ⟨i2,w,b,d⟩ := (hB _).mp hi
  apply d
  apply step _ _ i2 b
  intro y j e yi
  exact Classical.byContradiction fun n =>
    min y yi ((hB _).mpr ⟨ha _ (c y ⟨j,e⟩),j,e,n⟩)

theorem amalgamate (it : Iteration M P L T D) (o : M.Ordinal a)
    (hp : M.mem p P) (pr : Prefix M p a q) (hz : M.mem z P)
    (ez : early M z a) (b : below M D z q) : common M P L p z := by
  obtain ⟨gp,lp⟩ := (it.conditions _).mp hp
  obtain ⟨gz,lz⟩ := (it.conditions _).mp hz
  obtain ⟨r,g,rz,rows⟩ := splice_graph gp gz ez
  have lo : below M D r p := by
    intro x w pw
    by_cases hx : M.mem x a
    · obtain ⟨v,zv,e⟩ := b x w ((restrict_pair pr _ _).mpr ⟨pw,hx⟩)
      refine ⟨v,(rows _ _).mpr (.inl zv),?_⟩
      rcases e with t|⟨l,h,t⟩
      · exact .inl t
      · exact .inr ⟨l,(shorten rz (o.1 _ hx)).mp h,t⟩
    · exact ⟨w,(rows _ _).mpr (.inr ⟨pw,hx⟩),.inl rfl⟩
  have hr : M.mem r P := by
    apply no_bad_coordinate it g
    intro x v x2 rv valid
    rcases (rows _ _).mp rv with t|t
    · obtain ⟨k,w,c,e,d⟩ := lz _ _ t
      exact ⟨k,w,(shorten rz (o.1 _ (ez _ ⟨v,t⟩))).mp c,e,d⟩
    · obtain ⟨k,w,c,rfl,d⟩ := lp _ _ t.1
      obtain ⟨s,h⟩ := prefix_exists M r x
      have ox := ord_mem M.laws.omegaTwo_spec.1.1 x2
      have ks := prefix_condition it hp ox c
      have ss := allowed_prefix h ox g valid it
      exact ⟨s,_,h,rfl,it.strengthen x v _ _ x2 ks ss (prefix_early c) (prefix_early h)
        ((it.order _ _ ss ks).mpr (both_prefixes ox h c lo)) d⟩
  refine ⟨r,hr,(it.order _ _ hr hp).mpr lo,(it.order _ _ hr hz).mpr ?_⟩
  exact fun x v e => ⟨v,(rows _ _).mpr (.inl e),.inl rfl⟩

theorem Iteration.projections (it : Iteration M P L T D) : Projections M P L := by
  constructor
  intro a ha p q hp pr
  have o := ord_mem M.laws.omegaTwo_spec.1.1 ha
  have hq := prefix_condition it hp o pr
  refine ⟨hq,(it.order _ _ hp hq).mpr ?_,?_,?_⟩
  · exact fun _ v e => ⟨v,((pr _).mp e).1,.inl rfl⟩
  · intro z hz ez l
    exact (it.order _ _ hq hz).mpr (below_restrict o pr ((it.order _ _ hp hz).mp l) ez)
  · intro z hz ez l
    exact amalgamate it o hp pr hz ez ((it.order _ _ hz hq).mp l)

end IU16410.ZFCModel.Bank13B2
