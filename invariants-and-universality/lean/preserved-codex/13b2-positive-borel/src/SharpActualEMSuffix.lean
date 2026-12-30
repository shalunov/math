import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {n k : V.obj}

/-- Write the suffix test with graph edges so that it is available
for internal separation on the upper endpoint. -/
private def suffixAt (V : ZFCModel.{0}) (w z k n : V.obj) : Prop :=
  ∃ m r, V.mem m w ∧ V.mem z m ∧ V.Map r m n ∧ V.atPair r z k ∧
    (∀ a b x y, V.atPair r a x → V.atPair r b y → V.mem a b → V.mem x y) ∧
    ∀ h, V.mem h n → ¬ V.mem h k → ∃ u, V.mem u m ∧ V.atPair r u h

private theorem suffixStart (V : ZFCModel.{0}) (k : V.obj) :
    suffixAt V V.omega V.empty k (V.succ k) := by
  have kk : V.mem k (V.succ k) := (V.mem_succ _ _).mpr (.inr rfl)
  have zz : V.mem V.empty (V.succ V.empty) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨R,rel⟩ := V.relate (V.succ V.empty) (V.succ k) (V.env k)
    (fun s => s 1 = s 2) (by int16410)
  change V.Rel (V.succ V.empty) (V.succ k) R (fun _ y => y = k) at rel
  obtain ⟨rm,_⟩ := rel.map (fun _ _ => ⟨k,kk,rfl,fun _ _ e => e⟩)
  have first := (rel.2 _ _ zz kk).mpr rfl
  refine ⟨_,R,V.laws.infinity.1.2 _ V.laws.infinity.1.1,zz,rm,first,?_,?_⟩
  · intro a b x y _ by' ab
    have be := ((V.mem_succ _ _).mp (pair_domain rm by').1).resolve_left (V.laws.empty_spec _)
    exact (V.laws.empty_spec _ (be ▸ ab)).elim
  · intro h hs hk
    have eq := ((V.mem_succ _ _).mp hs).resolve_left hk
    exact ⟨_,zz,eq.symm ▸ first⟩

private theorem suffixExtend (prev : suffixAt V V.omega V.empty k n) :
    suffixAt V V.omega V.empty k (V.succ n) := by
  obtain ⟨m,r,mw,zm,rm,first,inc,cover⟩ := prev
  have lift {j h : V.obj} (hj : V.mem h j) : V.mem h (V.succ j) :=
    (V.mem_succ _ _).mpr (.inl hj)
  have endAt (j : V.obj) : V.mem j (V.succ j) := (V.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨R,rel⟩ := V.relate (V.succ m) (V.succ n) (push m (push n (V.env r)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 4) (s 0) (s 1)) ∨
      (s 0 = s 2 ∧ s 1 = s 3)) (by int16410)
  change V.Rel (V.succ m) (V.succ n) R
    (fun h y => (V.mem h m ∧ V.atPair r h y) ∨ (h = m ∧ y = n)) at rel
  obtain ⟨map,_⟩ := rel.map (fun h hs => by
    rcases (V.mem_succ _ _).mp hs with hm|rfl
    · refine ⟨_,lift (rm.2 _ hm).1,.inl ⟨hm,(rm.2 _ hm).2⟩,?_⟩
      rintro y _ (⟨_,hy⟩|⟨eq,_⟩)
      · exact (map_at rm hy).symm
      · exact (IU16410.not_self V _ (eq ▸ hm)).elim
    · refine ⟨_,endAt n,.inr ⟨rfl,rfl⟩,?_⟩
      rintro y _ (⟨bad,_⟩|⟨_,eq⟩)
      · exact (IU16410.not_self V _ bad).elim
      · exact eq)
  have old {h y : V.obj} (hy : V.atPair r h y) : V.atPair R h y := by
    obtain ⟨hm,yn⟩ := pair_domain rm hy
    exact (rel.2 _ _ (lift hm) (lift yn)).mpr (.inl ⟨hm,hy⟩)
  have read {h y : V.obj} (hy : V.atPair R h y) :=
    (rel.2 _ _ (pair_domain map hy).1 (pair_domain map hy).2).mp hy
  refine ⟨_,R,V.laws.infinity.1.2 _ mw,lift zm,map,old first,?_,?_⟩
  · intro a b x y ax by' ab
    have am := (ord_mem V.omega_ord mw).1
    have below : V.mem a m := by
      rcases (read by') with ⟨bm,_⟩|⟨rfl,_⟩
      · exact am _ bm _ ab
      · exact ab
    have ra := ((read ax).resolve_right (fun e => IU16410.not_self V _ (e.1 ▸ below))).2
    rcases read by' with ⟨_,rb⟩|⟨_,rfl⟩
    · exact inc _ _ _ _ ra rb ab
    exact (pair_domain rm ra).2
  · intro h hs hk
    rcases (V.mem_succ _ _).mp hs with hn|rfl
    · obtain ⟨u,um,uh⟩ := cover _ hn hk
      exact ⟨u,lift um,old uh⟩
    exact ⟨_,endAt m,(rel.2 _ _ (endAt m) (endAt _)).mpr (.inr ⟨rfl,rfl⟩)⟩

/-- Enumerate the entire suffix starting at k in increasing order.
Internal Foundation on the least bad endpoint covers nonstandard n and k. -/
theorem sharp_actual_em_suffix (V : ZFCModel.{0}) {n k : V.obj}
    (nw : V.mem n V.omega) (kn : V.mem k n) :
    ∃ m r, V.mem m V.omega ∧ V.mem V.empty m ∧ V.Map r m n ∧ V.app r V.empty = k ∧
      (∀ a b, V.mem a m → V.mem b m → V.mem a b → V.mem (V.app r a) (V.app r b)) ∧
      ∀ h, V.mem h n → ¬ V.mem h k → ∃ u, V.mem u m ∧ V.app r u = h := by
  obtain ⟨Bad,cut⟩ := V.cut (V.succ n) (push V.omega (push V.empty (V.env k)))
    (fun s => V.mem (s 3) (s 0) ∧ ¬ suffixAt V (s 1) (s 2) (s 3) (s 0))
    (by
      unfold suffixAt
      repeat first | apply D.graph | apply D.atom | apply D.atPair | apply D.both
                   | apply D.neg | apply D.imp | apply D.some | apply D.every)
  change ∀ h, V.mem h Bad ↔ V.mem h (V.succ n) ∧ V.mem k h ∧
    ¬ suffixAt V V.omega V.empty k h at cut
  have found : suffixAt V V.omega V.empty k n := by
    apply Classical.byContradiction
    intro no
    have nb := (cut n).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),kn,no⟩
    obtain ⟨h,hb,least⟩ := V.laws.foundation Bad (nonempty_set nb)
    obtain ⟨hs,kh,bad⟩ := (cut _).mp hb
    have sw := V.laws.infinity.1.2 _ nw
    rcases V.pred h (V.omega_ord.1 _ sw _ hs) with rfl|⟨l,_,rfl⟩
    · exact (V.laws.empty_spec _ kh).elim
    apply bad
    rcases (V.mem_succ _ _).mp kh with kl|eq
    · have ls : V.mem l (V.succ l) := (V.mem_succ _ _).mpr (.inr rfl)
      have ln := (ord_mem V.omega_ord sw).1 _ hs _ ls
      exact suffixExtend (Classical.byContradiction fun fail =>
        least _ ls ((cut l).mpr ⟨ln,kl,fail⟩))
    · subst k
      exact suffixStart V _
  obtain ⟨m,r,mw,zm,rm,first,inc,cover⟩ := found
  refine ⟨m,r,mw,zm,rm,map_at rm first,fun a b am bm =>
    inc _ _ _ _ (rm.2 _ am).2 (rm.2 _ bm).2,fun h hn hk => ?_⟩
  obtain ⟨u,um,uh⟩ := cover _ hn hk
  exact ⟨u,um,map_at rm uh⟩

end IU13B2.Dyadic.InternalTree.Loom
