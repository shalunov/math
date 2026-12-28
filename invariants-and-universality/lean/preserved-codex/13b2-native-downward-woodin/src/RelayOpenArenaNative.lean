import RelayReachabilityClosureNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T B J G K F A f run : V.obj}

theorem reach_policy (r : ReachRank V P T B J G K F) :
    ∃ A f, (∀ x, V.mem x A ↔ V.mem x G ∧ V.mem x T ∧ ¬V.mem x B) ∧
      V.Map f A G ∧ ∀ x, V.mem x A →
        V.atPair J x (V.app f x) ∧
          V.mem (V.app F (V.app f x)) (V.app F x) := by
  obtain ⟨A,a⟩ := V.cut G (push T (V.env B))
    (fun s => V.mem (s 0) (s 1) ∧ ¬V.mem (s 0) (s 2)) (by sets16410)
  change ∀ x, V.mem x A ↔ V.mem x G ∧ V.mem x T ∧ ¬V.mem x B at a
  obtain ⟨E,e⟩ := V.relate A G (push J (V.env F))
    (fun s => V.atPair (s 2) (s 0) (s 1) ∧ ∃ u v,
      V.atPair (s 3) (s 0) u ∧ V.atPair (s 3) (s 1) v ∧ V.mem v u)
    (by sets16410)
  change V.Rel A G E (fun x y => V.atPair J x y ∧ ∃ u v,
    V.atPair F x u ∧ V.atPair F y v ∧ V.mem v u) at e
  obtain ⟨f,m,t⟩ := select e (by
    intro x hx
    obtain ⟨g,xt,xb⟩ := (a _).mp hx
    have xa := (r.2.2.1.map.2 _ g).2
    rcases r.2.2.2 _ _ xa with h|⟨_,y,hy,j,b,yb,z⟩|⟨h,_⟩
    · exact (xb h).elim
    · exact ⟨y,hy,j,_,b,xa,yb,z⟩
    · exact (h xt).elim)
  refine ⟨A,f,a,m,?_⟩
  intro x hx
  obtain ⟨j,u,v,xu,yv,z⟩ := t _ hx
  exact ⟨j,by rwa [map_at r.2.2.1.map xu,map_at r.2.2.1.map yv]⟩

theorem every_reach_policy_run_hits (r : ReachRank V P T B J G K F)
    (a : ∀ x, V.mem x A ↔ V.mem x G ∧ V.mem x T ∧ ¬V.mem x B)
    (m : V.Map f A G)
    (lower : ∀ x, V.mem x A → V.mem (V.app F (V.app f x)) (V.app F x))
    (p : V.Map run V.omega P)
    (start : V.mem (V.app run V.empty) G)
    (legal : ∀ n, V.mem n V.omega → V.atPair J (V.app run n) (V.app run (V.succ n)))
    (consistent : ∀ n, V.mem n V.omega → V.mem (V.app run n) A →
      V.app run (V.succ n) = V.app f (V.app run n)) :
    ∃ n, V.mem n V.omega ∧ V.mem (V.app run n) B := by
  classical
  apply Classical.byContradiction
  intro none
  have next (n) (hn : V.mem n V.omega) (gx : V.mem (V.app run n) G) :
      V.mem (V.app run (V.succ n)) G ∧
        V.mem (V.app F (V.app run (V.succ n))) (V.app F (V.app run n)) := by
    have no := fun x => none ⟨n,hn,x⟩
    have fm := r.2.2.1.map
    have s := (p.2 _ (V.laws.infinity.1.2 _ hn)).1
    by_cases xt : V.mem (V.app run n) T
    · have w := (a _).mpr ⟨gx,xt,no⟩
      rw [consistent _ hn w]
      exact ⟨(m.2 _ w).1,lower _ w⟩
    · rcases r.2.2.2 _ _ (fm.2 _ gx).2 with b|⟨b,_⟩|⟨_,h⟩
      · exact (no b).elim
      · exact (xt b).elim
      · obtain ⟨yg,_,b,yb,t⟩ := h _ s (legal _ hn)
        exact ⟨yg,by rwa [map_at fm yb]⟩
  have inG : ∀ n, V.mem n V.omega → ∀ x, V.atPair run n x → V.mem x G := by
    refine V.induct (push run (V.env G))
      (fun s => ∀ a, V.atPair (s 1) (s 0) a → V.mem a (s 2))
      (by sets16410) ?_ ?_
    · intro a e
      exact map_at p e ▸ start
    · intro n hn ih x xr
      exact map_at p xr ▸ (next _ hn (ih _ (p.2 _ hn).2)).1
  obtain ⟨Z,z⟩ := V.cut K (push V.omega (push run (V.env F)))
    (fun s => ∃ n x, V.mem n (s 1) ∧ V.atPair (s 2) n x ∧ V.atPair (s 3) x (s 0))
    (by sets16410)
  change ∀ b, V.mem b Z ↔ V.mem b K ∧ ∃ n x, V.mem n V.omega ∧
    V.atPair run n x ∧ V.atPair F x b at z
  have fm := r.2.2.1.map
  have e := V.laws.infinity.1.1
  have non := (z _).mpr ⟨(fm.2 _ start).1,_,_,e,(p.2 _ e).2,(fm.2 _ start).2⟩
  obtain ⟨b,hb,min⟩ := V.laws.foundation Z (fun eq => V.laws.empty_spec _ (eq ▸ non))
  obtain ⟨_,n,x,hn,nx,xb⟩ := (z _).mp hb
  have gx := inG _ hn _ (p.2 _ hn).2
  obtain ⟨gY,fall⟩ := next _ hn gx
  rw [map_at p nx,map_at fm xb] at fall
  have nn := V.laws.infinity.1.2 _ hn
  exact min _ fall ((z _).mpr ⟨(fm.2 _ gY).1,_,_,nn,(p.2 _ nn).2,(fm.2 _ gY).2⟩)

/-- The internally ranked player wins from every point of the attractor.
On its complement the closed player wins under the existing internal safety
policy (these are exhaustive, not a determinacy postulate). -/
theorem open_arena_attractor_strategy (V : ZFCModel.{0}) (P T B J : V.obj) (bp : V.sub B P) :
    ∃ G K F A f, ReachRank V P T B J G K F ∧ BackwardClosedPositions V P T B J G ∧
      (∀ C, BackwardClosedPositions V P T B J C → V.sub G C) ∧
      (∀ x, V.mem x A ↔ V.mem x G ∧ V.mem x T ∧ ¬V.mem x B) ∧
      V.Map f A G ∧ (∀ x, V.mem x A → V.atPair J x (V.app f x)) ∧
      ∀ u, V.Map u V.omega P → V.mem (V.app u V.empty) G →
        (∀ n, V.mem n V.omega → V.atPair J (V.app u n) (V.app u (V.succ n))) →
        (∀ n, V.mem n V.omega → V.mem (V.app u n) A →
          V.app u (V.succ n) = V.app f (V.app u n)) →
        ∃ n, V.mem n V.omega ∧ V.mem (V.app u n) B := by
  obtain ⟨G,K,F,r,h,u⟩ := reach_region_least V P T B J bp
  obtain ⟨A,f,a,m,w⟩ := reach_policy r
  exact ⟨G,K,F,A,f,r,h,u,a,m,fun _ i => (w _ i).1,
    fun _ p g j c => every_reach_policy_run_hits r a m (fun _ i => (w _ i).2) p g j c⟩

end IU13B2.Dyadic.InternalTree.Loom
