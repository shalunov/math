import RelayReachabilityGlobalNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T B J G K F x : V.obj}

theorem ReachRank.adjoin_owner (r : ReachRank V P T B J G K F) (xp : V.mem x P)
    (good : V.mem x B ∨
      (V.mem x T ∧ ∃ y, V.mem y G ∧ V.atPair J x y) ∨
      (¬V.mem x T ∧ ∀ y, V.mem y P → V.atPair J x y → V.mem y G)) :
    ∃ a, RankOccurs V P T B J x a := by
  classical
  by_cases xg : V.mem x G
  · exact ⟨_,G,K,F,r,(r.2.2.1.map.2 _ xg).2⟩
  let H := V.adjoin G x
  let U := V.succ K
  have Uo : V.Ordinal U := ordinal_succ_native r.1
  have kU : V.mem K U := (V.mem_succ _ _).mpr (.inr rfl)
  have gH : V.sub G H := fun y hy => (V.adjoin_iff _ _ _).mpr (.inl hy)
  have hP : V.sub H P := fun _ hy =>
    ((V.adjoin_iff _ _ _).mp hy).elim (r.2.1 _) (fun eq => eq.symm ▸ xp)
  have fm := r.2.2.1.map
  have fw : V.Map F G U := ⟨fm.1,fun y hy =>
    ⟨(V.mem_succ _ _).mpr (.inl (fm.2 _ hy).1),(fm.2 _ hy).2⟩⟩
  obtain ⟨Q,q,sub,z⟩ := levy_extend_domain fw gH kU
  have kq := z _ ((V.adjoin_iff _ _ _).mpr (.inr rfl)) xg
  have lift (y b w) (e : RankEdge V J G F y b w) : RankEdge V J H Q y b w :=
    ⟨gH _ e.1,e.2.1,by obtain ⟨c,f,cb⟩ := e.2.2; exact ⟨c,sub _ f,cb⟩⟩
  have topEdge (y) (yg : V.mem y G) (j : V.atPair J x y) : RankEdge V J H Q x K y :=
    ⟨gH _ yg,j,_,sub _ (fm.2 _ yg).2,(fm.2 _ yg).1⟩
  refine ⟨K,H,U,Q,⟨Uo,hP,LevyGraph.of_map q,?_⟩,kq⟩
  intro y b yb
  rcases (V.adjoin_iff _ _ _).mp (pair_domain q yb).1 with yg|rfl
  · have f := (fm.2 _ yg).2
    have eq := (map_at q yb).symm.trans (map_at q (sub _ f))
    subst b
    rcases r.2.2.2 _ _ f with base|⟨lead,w,e⟩|⟨reply,e⟩
    · exact .inl base
    · exact .inr (.inl ⟨lead,w,lift _ _ _ e⟩)
    · exact .inr (.inr ⟨reply,fun t tp xy => lift _ _ _ (e t tp xy)⟩)
  · have eq := (map_at q yb).symm.trans (map_at q kq)
    subst b
    rcases good with base|⟨lead,y,yg,xy⟩|⟨reply,e⟩
    · exact .inl base
    · exact .inr (.inl ⟨lead,y,topEdge _ yg xy⟩)
    · exact .inr (.inr ⟨reply,fun t tp xy => topEdge _ (e t tp xy) xy⟩)

theorem reach_region_least (V : ZFCModel.{0}) (P T B J : V.obj) (bp : V.sub B P) :
    ∃ G K F, ReachRank V P T B J G K F ∧ BackwardClosedPositions V P T B J G ∧
      ∀ A, BackwardClosedPositions V P T B J A → V.sub G A := by
  classical
  obtain ⟨G,K,F,r,g⟩ := rank_region_global V P T B J
  have wins (x) (hx : V.mem x P)
      (s : V.mem x B ∨
        (V.mem x T ∧ ∃ y, V.mem y G ∧ V.atPair J x y) ∨
        (¬V.mem x T ∧ ∀ y, V.mem y P → V.atPair J x y → V.mem y G)) : V.mem x G := by
    obtain ⟨a,h⟩ := r.adjoin_owner hx s
    exact (g _).mpr (leastReachRank_exists h)
  refine ⟨G,K,F,r,⟨r.2.1,fun x h => wins _ (bp _ h) (.inl h),
    fun x xp s => wins _ xp (.inr s)⟩,?_⟩
  intro A h x gx
  apply Classical.byContradiction
  intro xout
  obtain ⟨D,d⟩ := V.cut K (push F (V.env A))
    (fun s => ∃ y, V.atPair (s 1) y (s 0) ∧ ¬V.mem y (s 2)) (by sets16410)
  change ∀ a, V.mem a D ↔ V.mem a K ∧ ∃ y, V.atPair F y a ∧ ¬V.mem y A at d
  have fm := r.2.2.1.map
  have z := (d _).mpr ⟨(fm.2 _ gx).1,x,(fm.2 _ gx).2,xout⟩
  obtain ⟨a,v,min⟩ := V.laws.foundation D (fun eq => V.laws.empty_spec _ (eq ▸ z))
  obtain ⟨ak,y,yF,yo⟩ := (d _).mp v
  have yp := r.2.1 _ (pair_domain fm yF).1
  have inside (t) (e : RankEdge V J G F y a t) : V.mem t A := by
    obtain ⟨_,_,b,tF,ba⟩ := e
    exact Classical.byContradiction (fun no => min b ba ((d _).mpr ⟨(pair_domain fm tF).2,t,tF,no⟩))
  apply yo
  rcases r.2.2.2 _ _ yF with hb|⟨lead,t,e⟩|⟨reply,e⟩
  · exact h.2.1 _ hb
  · exact h.2.2 _ yp (.inl ⟨lead,t,inside _ e,e.2.1⟩)
  · exact h.2.2 _ yp (.inr ⟨reply,fun t tp yt => inside _ (e _ tp yt)⟩)

end IU13B2.Dyadic.InternalTree.Loom
