import RelayGameRoleShiftNative
import RelayOpenClosedDeterminedNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T J R x : V.obj}

/-- Legal-position arena with no-move losses made explicit by terminal
self-loops, so an internal strategy is never credited from an empty play
quantifier at a dead end. T marks the open player's turn. -/
def AuxiliaryMove (V : ZFCModel.{0}) (P J x y : V.obj) : Prop :=
  V.atPair J x y ∨ (x = y ∧ ∀ z, V.mem z P → ¬V.atPair J x z)

def AuxiliaryLoss (V : ZFCModel.{0}) (P T J x : V.obj) : Prop :=
  ¬V.mem x T ∧ ∀ z, V.mem z P → ¬V.atPair J x z

theorem auxiliary_arena (V : ZFCModel.{0}) (P T J : V.obj) :
    ∃ B R, (∀ x, V.mem x B ↔ V.mem x P ∧ AuxiliaryLoss V P T J x) ∧
      V.Rel P P R (AuxiliaryMove V P J) ∧
      ∀ x, V.mem x P → ∃ y, V.mem y P ∧ V.atPair R x y := by
  classical
  obtain ⟨B,b⟩ := V.cut P (push P (push T (V.env J)))
    (fun s => AuxiliaryLoss V (s 1) (s 2) (s 3) (s 0)) (by unfold AuxiliaryLoss; sets16410)
  obtain ⟨R,r⟩ := V.relate P P (push P (V.env J))
    (fun s => AuxiliaryMove V (s 2) (s 3) (s 0) (s 1)) (by unfold AuxiliaryMove; sets16410)
  change V.Rel P P R (AuxiliaryMove V P J) at r
  refine ⟨B,R,b,r,?_⟩
  intro x xp
  by_cases live : ∃ y, V.mem y P ∧ V.atPair J x y
  · obtain ⟨y,yp,j⟩ := live
    exact ⟨y,yp,(r.2 _ _ xp yp).mpr (.inl j)⟩
  · exact ⟨x,xp,(r.2 _ _ xp xp).mpr (.inr ⟨rfl,fun y yp j => live ⟨y,yp,j⟩⟩)⟩

/-- If the arena is total, each actual coded partial policy with legal moves
has at least one actual internal play compatible with it. -/
theorem arena_policy_has_play {A Y f : V.obj}
    (total : ∀ x, V.mem x P → ∃ y, V.mem y P ∧ V.atPair R x y)
    (Yp : V.sub Y P) (m : V.Map f A Y)
    (rule : ∀ x, V.mem x A → V.atPair R x (V.app f x))
    (xp : V.mem x P) :
    ∃ u, V.Map u V.omega P ∧ V.app u V.empty = x ∧
      (∀ n, V.mem n V.omega → V.atPair R (V.app u n) (V.app u (V.succ n))) ∧
      ∀ n, V.mem n V.omega → V.mem (V.app u n) A →
        V.app u (V.succ n) = V.app f (V.app u n) := by
  classical
  obtain ⟨S,s⟩ := V.relate P P (push R (push A (V.env f)))
    (fun q => V.atPair (q 2) (q 0) (q 1) ∧
      (V.mem (q 0) (q 3) → V.atPair (q 4) (q 0) (q 1))) (by sets16410)
  change V.Rel P P S (fun x y => V.atPair R x y ∧ (V.mem x A → V.atPair f x y)) at s
  obtain ⟨c,cm,cs⟩ := select s (by
    intro x hx
    by_cases a : V.mem x A
    · exact ⟨_,Yp _ (m.2 _ a).1,rule _ a,fun _ => (m.2 _ a).2⟩
    · obtain ⟨y,hy,r⟩ := total _ hx
      exact ⟨y,hy,r,fun e => (a e).elim⟩)
  obtain ⟨u,um,ur⟩ := V.iterate cm xp
  have eq n (hn : V.mem n V.omega) := V.run_eval cm um ur n hn
  refine ⟨u,um,map_at um ur.1,?_ ,?_⟩
  · intro n hn
    rw [eq _ hn]
    exact (cs _ (um.2 _ hn).1).1
  · intro n hn d
    rw [eq _ hn]
    exact (map_at m ((cs _ (um.2 _ hn).1).2 d)).symm

theorem internal_auxiliary_arena_determined (V : ZFCModel.{0}) (P T J x : V.obj)
    (xp : V.mem x P) :
    ∃ B R, (∀ x, V.mem x B ↔ V.mem x P ∧ AuxiliaryLoss V P T J x) ∧
      V.Rel P P R (AuxiliaryMove V P J) ∧
      (∀ x, V.mem x P → ∃ y, V.mem y P ∧ V.atPair R x y) ∧
      (InternalArenaWin V P T B R x true ∨ InternalArenaWin V P T B R x false) := by
  obtain ⟨B,R,b,r,t⟩ := auxiliary_arena V P T J
  exact ⟨B,R,b,r,t,internal_open_closed_determined V P T B R x
    (fun _ w => ((b _).mp w).1) xp⟩

end IU13B2.Dyadic.InternalTree.Loom
