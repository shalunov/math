import RelayOpenArenaNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def InternalArenaWin (V : ZFCModel.{0}) (P T B J x : V.obj) (reach : Bool) : Prop :=
  ∃ A Y f, V.sub A P ∧ V.sub Y P ∧ V.Map f A Y ∧
    (∀ y, V.mem y A → V.atPair J y (V.app f y)) ∧
    (∀ y, V.mem y A → (V.mem y T ↔ reach = true)) ∧
    ∀ u, V.Map u V.omega P → V.app u V.empty = x →
      (∀ n, V.mem n V.omega → V.atPair J (V.app u n) (V.app u (V.succ n))) →
      (∀ n, V.mem n V.omega → V.mem (V.app u n) A →
        V.app u (V.succ n) = V.app f (V.app u n)) →
      (if reach then ∃ n, V.mem n V.omega ∧ V.mem (V.app u n) B
       else ∀ n, V.mem n V.omega → ¬V.mem (V.app u n) B)

private theorem safety_for_exact_region {V : ZFCModel.{0}} {P T B J G : V.obj}
    (g : BackwardClosedPositions V P T B J G) :
    ∃ S K f, (∀ x, V.mem x S ↔ V.mem x P ∧ ¬V.mem x G) ∧
      (∀ x, V.mem x K ↔ V.mem x S ∧ ¬V.mem x T) ∧
      V.Map f K S ∧ (∀ x, V.mem x K → V.atPair J x (V.app f x)) ∧
      (∀ x y, V.mem x S → V.mem x T → V.mem y P → V.atPair J x y → V.mem y S) := by
  classical
  obtain ⟨S,s⟩ := V.cut P (V.env G) (fun z => ¬V.mem (z 0) (z 1)) (by sets16410)
  obtain ⟨K,k⟩ := V.cut S (V.env T) (fun z => ¬V.mem (z 0) (z 1)) (by sets16410)
  obtain ⟨R,r⟩ := V.relate K S (V.env J) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  change V.Rel K S R (V.atPair J) at r
  obtain ⟨f,m,p⟩ := select r (by
    intro x hx
    obtain ⟨xs,xt⟩ := (k _).mp hx
    obtain ⟨xp,xg⟩ := (s _).mp xs
    have e : ∃ y, V.mem y P ∧ V.atPair J x y ∧ ¬V.mem y G := by
      apply Classical.byContradiction
      intro none
      exact xg (g.2.2 _ xp (.inr ⟨xt,fun y yp j =>
        Classical.byContradiction (fun yg => none ⟨y,yp,j,yg⟩)⟩))
    obtain ⟨y,py,j,yg⟩ := e
    exact ⟨y,(s _).mpr ⟨py,yg⟩,j⟩)
  refine ⟨S,K,f,s,k,m,p,fun x y xs xt yp j => (s _).mpr ⟨yp,?_⟩⟩
  exact fun yg => ((s _).mp xs).2 (g.2.2 _ ((s _).mp xs).1 (.inl ⟨xt,y,yg,j⟩))

private theorem every_safe_run {V : ZFCModel.{0}}
    {P T B J A S K f run : V.obj}
    (closed : BackwardClosedPositions V P T B J A)
    (safe : ∀ x, V.mem x S ↔ V.mem x P ∧ ¬V.mem x A)
    (ours : ∀ x, V.mem x K ↔ V.mem x S ∧ ¬V.mem x T)
    (fmap : V.Map f K S)
    (opponent : ∀ x y, V.mem x S → V.mem x T → V.mem y P →
      V.atPair J x y → V.mem y S)
    (r : V.Map run V.omega P)
    (start : V.mem (V.app run V.empty) S)
    (legal : ∀ n, V.mem n V.omega → V.atPair J (V.app run n) (V.app run (V.succ n)))
    (consistent : ∀ n, V.mem n V.omega → V.mem (V.app run n) K →
      V.app run (V.succ n) = V.app f (V.app run n)) :
    ∀ n, V.mem n V.omega →
      V.mem (V.app run n) S ∧ ¬V.mem (V.app run n) B := by
  classical
  have allSafe : ∀ n, V.mem n V.omega →
      ∀ a, V.atPair run n a → V.mem a S := by
    refine V.induct (push run (V.env S))
      (fun s => ∀ a, V.atPair (s 1) (s 0) a → V.mem a (s 2))
      (by sets16410) ?_ ?_
    · intro a e
      exact map_at r e ▸ start
    · intro n hn ih a na
      have safe₀ : V.mem (V.app run n) S := ih _ (r.2 _ hn).2
      have eq := map_at r na
      by_cases t : V.mem (V.app run n) T
      · exact eq ▸ opponent _ _ safe₀ t (r.2 _ (V.laws.infinity.1.2 _ hn)).1 (legal _ hn)
      · have q := (fmap.2 _ ((ours _).mpr ⟨safe₀,t⟩)).1
        exact ((consistent _ hn ((ours _).mpr ⟨safe₀,t⟩)).symm.trans eq) ▸ q
  intro n hn
  have q := allSafe _ hn _ (r.2 _ hn).2
  exact ⟨q,fun b => ((safe _).mp q).2 (closed.2.1 _ b)⟩

/-- Internal open/closed arena determinacy. Both strategies are genuine
sets of the same model, and the tests quantify over its actual ω-runs. -/
theorem internal_open_closed_determined (V : ZFCModel.{0}) (P T B J x : V.obj)
    (bp : V.sub B P) (xp : V.mem x P) :
    InternalArenaWin V P T B J x true ∨ InternalArenaWin V P T B J x false := by
  classical
  obtain ⟨G,K,F,A,f,r,h,_,a,m,edge,win⟩ := open_arena_attractor_strategy V P T B J bp
  by_cases gx : V.mem x G
  · apply Or.inl
    refine ⟨A,G,f,fun x xA => r.2.1 _ ((a _).mp xA).1,r.2.1,m,edge,?_ ,?_⟩
    · exact fun y hy => iff_of_true ((a _).mp hy).2.1 rfl
    · intro u p start legal cons
      exact win _ p (start.symm ▸ gx) legal cons
  · apply Or.inr
    obtain ⟨S,L,g,s,l,k,ge,o⟩ := safety_for_exact_region h
    refine ⟨L,S,g,fun y hy => ((s _).mp ((l _).mp hy).1).1,
      fun y hy => ((s _).mp hy).1,k,ge,?_ ,?_⟩
    · exact fun y hy => iff_of_false ((l _).mp hy).2 (by decide)
    · intro u p start legal cons n hn
      exact (every_safe_run h s l k o p (start.symm ▸ (s _).mpr ⟨xp,gx⟩)
        legal cons n hn).2

end IU13B2.Dyadic.InternalTree.Loom
