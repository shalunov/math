import RelayCollapsedLegalMovesNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T B J : V.obj}

/-- A set of positions closed under the reachability player's exact two
backward rules. T lists that player's turns, and J is the legal edge set. -/
def BackwardClosedPositions (V : ZFCModel.{0}) (P T B J A : V.obj) : Prop :=
  V.sub A P ∧ V.sub B A ∧
  ∀ x, V.mem x P →
    ((V.mem x T ∧ ∃ y, V.mem y A ∧ V.atPair J x y) ∨
      (¬V.mem x T ∧ ∀ y, V.mem y P → V.atPair J x y → V.mem y A)) →
    V.mem x A

theorem least_backward_closed (V : ZFCModel.{0}) (P T B J : V.obj) (hB : V.sub B P) :
    ∃ A, BackwardClosedPositions V P T B J A ∧
      ∀ C, BackwardClosedPositions V P T B J C → V.sub A C := by
  obtain ⟨A,d⟩ := V.cut P (push P (push T (push B (V.env J))))
    (fun s => ∀ C, BackwardClosedPositions V (s 1) (s 2) (s 3) (s 4) C →
      V.mem (s 0) C)
    (by unfold BackwardClosedPositions Sets.sub; sets16410)
  change ∀ x, V.mem x A ↔ V.mem x P ∧
    ∀ C, BackwardClosedPositions V P T B J C → V.mem x C at d
  have least (C) (h : BackwardClosedPositions V P T B J C) : V.sub A C :=
    fun x hx => ((d _).mp hx).2 _ h
  refine ⟨A,⟨fun x hx => ((d _).mp hx).1,
    fun x hx => (d _).mpr ⟨hB _ hx,fun C h => h.2.1 _ hx⟩,?_⟩,least⟩
  intro x hx move
  refine (d _).mpr ⟨hx,fun C h => h.2.2 _ hx ?_⟩
  rcases move with ⟨r,y,hy,e⟩|⟨r,q⟩
  · exact .inl ⟨r,y,least _ h _ hy,e⟩
  · exact .inr ⟨r,fun y hy e => least _ h _ (q _ hy e)⟩

/-- On the complement of the genuine least backward-closed set, every legal
opponent move stays safe and the safety player has a model-internal
one-step strategy. This is the safety half of the open-game argument. -/
theorem closed_safety_policy (V : ZFCModel.{0}) (P T B J : V.obj) (hB : V.sub B P) :
    ∃ A S K f, BackwardClosedPositions V P T B J A ∧
      (∀ x, V.mem x S ↔ V.mem x P ∧ ¬V.mem x A) ∧
      (∀ x, V.mem x K ↔ V.mem x S ∧ ¬V.mem x T) ∧
      V.Map f K S ∧ (∀ x, V.mem x K → V.atPair J x (V.app f x)) ∧
      (∀ x y, V.mem x S → V.mem x T → V.mem y P → V.atPair J x y → V.mem y S) := by
  classical
  obtain ⟨A,h,_⟩ := least_backward_closed V P T B J hB
  obtain ⟨S,d⟩ := V.cut P (V.env A) (fun s => ¬V.mem (s 0) (s 1)) (by sets16410)
  obtain ⟨K,k⟩ := V.cut S (V.env T) (fun s => ¬V.mem (s 0) (s 1)) (by sets16410)
  obtain ⟨U,u⟩ := V.relate K S (V.env J) (fun s => V.atPair (s 2) (s 0) (s 1)) (by sets16410)
  change V.Rel K S U (V.atPair J) at u
  obtain ⟨f,m,t⟩ := select u (by
    intro x hx
    obtain ⟨xs,xt⟩ := (k _).mp hx
    obtain ⟨xp,xa⟩ := (d _).mp xs
    have pos : ∃ y, V.mem y P ∧ V.atPair J x y ∧ ¬V.mem y A := by
      apply Classical.byContradiction
      intro q
      apply xa
      exact h.2.2 _ xp (.inr ⟨xt,fun y yP e =>
        Classical.byContradiction (fun z => q ⟨y,yP,e,z⟩)⟩)
    obtain ⟨y,yp,edge,ya⟩ := pos
    exact ⟨y,(d _).mpr ⟨yp,ya⟩,edge⟩)
  refine ⟨A,S,K,f,h,d,k,m,t,?_⟩
  intro x y xs xt yp edge
  obtain ⟨xp,xa⟩ := (d _).mp xs
  exact (d _).mpr ⟨yp,fun ya => xa (h.2.2 _ xp (.inl ⟨xt,y,ya,edge⟩))⟩

end IU13B2.Dyadic.InternalTree.Loom
