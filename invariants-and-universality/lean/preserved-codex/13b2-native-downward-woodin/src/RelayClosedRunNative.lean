import RelayClosedSafetyNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Every actual internal run respecting the closed player's selected moves
is safe. Induction is on that model's own ω, using the literal run graph. -/
theorem every_policy_run_safe {V : ZFCModel.{0}}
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
    (consistent : ∀ n, V.mem n V.omega → ¬V.mem (V.app run n) T →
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
        exact ((consistent _ hn t).symm.trans eq) ▸ q
  intro n hn
  have q := allSafe _ hn _ (r.2 _ hn).2
  exact ⟨q,fun b => ((safe _).mp q).2 (closed.2.1 _ b)⟩

end IU13B2.Dyadic.InternalTree.Loom
