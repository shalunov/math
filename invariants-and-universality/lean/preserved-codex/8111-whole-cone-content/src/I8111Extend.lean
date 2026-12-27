import I8111Join

/-! The fixed label determines the next enlarged letter. Actual arena strategy access projects to a move in the carried subtree. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


def Place (T : Tree M) (P : M.obj) (k : N M) (y p : M.obj) (n : N M) :=
  Run T P k n (cut (weave T k y p) n)

theorem Frame.start (b : Frame T P k E y p) : Place T P k y p (finish k) := by
  rw [Place,b.short]
  exact b.replyAt.1

theorem Frame.current (b : Frame T P k E y p) (l : finish k ≤ n) (r : Place T P k y p n) :
    carried T (cut (weave T k y p) n) n =
      residual T (carried T y (finish k)) (cut p n) := by
  rw [Run.after r (refl _) l,b.carry l,b.view]

theorem Frame.member (b : Frame T P k E y p) (l : finish k ≤ n) (r : Place T P k y p n) :
    M.mem (cut p n) (carried T y (finish k)) := by
  have t := (Run.state r (refl _)).2.1
  rw [b.current l r,b.view] at t
  exact res_sub _ _ _ _ t

theorem Frame.extend (b : Frame T P k E y p) (l : finish k ≤ n) (r : Place T P k y p n)
    (h : M.mem (cut p (S n)) (carried T y (finish k))) :
    Place T P k y p (S n) := by
  rw [Place,b.maps.split (down _),b.letter l]
  apply Run.append r (b.path.1.2 _ n.ok)
  have a := (b.replyAt.1.state (refl _)).1
  have e := path_order b.path (le_of_lt (next n))
  rw [b.current l r,b.view,← b.path.edge,
    rule_plain (ne_of_lt (tll (trans (earlier k) (later k)) l)).symm (ne_of_lt (tll (later k) l)).symm]
  exact ⟨(mem_res _ _ _ _).mpr ⟨h,.inl e⟩,(res_nested a.sub (b.path.2 _) e).symm⟩

theorem Frame.own (b : Frame T P k E y p) (v : Strategy (arena c k) False s)
    (l : finish k ≤ n) (r : Place T P k y p n) (t : Turn False n) :
    let u := cut (weave T k y p) n
    let x := raw M s u
    let g := snoc (cut p n) n x
    M.mem x T.alphabet ∧ M.mem g (carried T y (finish k)) ∧
      read M s u = M.ordered x (residual T (carried T y (finish k)) g) := by
  let u := cut (weave T k y p) n
  have run : Run T P k n u := r
  have len : depth (arena c k) u = n := run.1.length
  have dom : M.mem u (turns (arena c k) False M.omega) := by
    rw [turns_iff,len]
    exact ⟨run.node,t,n.ok⟩
  obtain ⟨x,R,h,_,e⟩ := (Challenge.letter T _).mp (v.1.2 _ dom)
  have z := v.2 _ dom
  rw [len,e] at z
  have w := arena_snoc c k run.node x R
  dsimp only at w
  rw [len] at w
  have j := (w.mp z).2
  rw [rule_plain (ne_of_lt (tll (trans (earlier k) (later k)) l)).symm
    (ne_of_lt (tll (later k) l)).symm,b.current l r,b.view] at j
  have a := (b.replyAt.1.state (refl _)).1
  have m := res_sub _ _ _ _ j.1
  have d := Challenge.child (b.path.2 n) h
  rw [b.path.depth_eq] at d
  have lab := j.2.trans (res_nested a.sub (a.sub _ m) d)
  dsimp only [Phase.raw]
  rw [e,fst_pair]
  exact ⟨h,m,by rw [lab]⟩

end IU8111DC.TreeGame.Challenge.One
