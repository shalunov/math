import I8111Safe

/-! Strategy fixing on every original internal level up to the vertex fixing bound. This characterizes projection on actual successors, including their labels. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Pushes (_D T : Tree M) (r : Prop) (n : N M) (G J s t : M.obj) :=
  ∀ h, M.mem h (turns T r n.v) →
    let z := read M J h
    read M G (snoc z (depth T h) (read M s z)) =
      snoc h (depth T h) (read M t h)

structure Fixing (d : Cover D T) (n : N M) (J : M.obj) : Prop where
  nodes : Fixes D T n d.node J
  levels : ∀ r (m : N M), m ≤ n → ∀ s, Legal D r m.v s →
    Pushes D T r m d.node J s (send (d.table r) m s)

theorem Fixing.reverse {d : Cover D T} (e : Fixing d n J) (l : m ≤ n)
    (v : Legal D r m.v s) (a : M.mem h (turns T r m.v)) :
    let z := read M J h
    read M J (snoc h (depth T h) (read M (send (d.table r) m s) h)) =
      snoc z (depth T h) (read M s z) := by
  obtain ⟨u,t,i⟩ := (turns_iff _ _ _ _).mp a
  have j := (slice_iff T n h).mpr ⟨u,le_of_lt (tll i l)⟩
  have y := ((slice_iff _ _ _).mp (e.nodes.backward.2 _ j)).1
  have w := e.nodes.length _ j
  have b : M.mem (read M J h) (turns D r m.v) := by rw [turns_iff,w]; exact ⟨y,t,i⟩
  have o := v.2 _ b
  have p := Phase.next_length y (v.1.2 _ b)
  rw [w] at o p
  have f := e.levels r m l s v h a
  dsimp only at f ⊢
  rw [← f]
  exact e.nodes.right _ ((slice_iff _ _ _).mpr ⟨o,by rw [p]; exact Sle.mpr (tll i l)⟩)

theorem short_push {μ : M.obj → M.obj → M.obj} (b : Zero.Causal (arena c k) T r μ)
    (early : ∀ s h, depth T h ≤ ask k → μ s h = Phase.raw M s (read M (inverseGraph T k) h))
    (ac : Brief824.Relative.choice M.toSets) (l : n ≤ ask k) (v : Legal (arena c k) r n.v s) :
    Pushes (arena c k) T r n (projectionGraph T P k) (inverseGraph T k) s
      (send (Zero.table (arena c k) T r μ) n s) := by
  obtain ⟨_,a⟩ := strategies_exist (arena c k) ac r
  obtain ⟨y,t,rfl⟩ := extend_using v a
  intro h u
  obtain ⟨p,o,i⟩ := (turns_iff _ _ _ _).mp u
  have j := tll (show depth T h < n from i) l
  have m := (slice_iff T (ask k) h).mpr ⟨p,le_of_lt j⟩
  have e := fixing c k
  have w : M.mem (read M (inverseGraph T k) h) (turns (arena c k) r n.v) := by
    rw [turns_iff,e.length _ m]
    exact ⟨((slice_iff _ _ _).mp (e.backward.2 _ m)).1,o,i⟩
  have d := Zero.short_step t p o (le_of_lt j)
  dsimp only at d ⊢
  rw [trim_get _ w,b.read t,trim_get _ u,(b.move_exact _ _).get (turns_sub T r (down n) _ u),
    early _ _ (le_of_lt j),← d.2 j]
  exact e.left _ ((slice_iff _ _ _).mpr ⟨d.1.2,by rw [Phase.next_length p d.1.1]; exact Sle.mpr j⟩)

end IU8111DC.TreeGame.Challenge
