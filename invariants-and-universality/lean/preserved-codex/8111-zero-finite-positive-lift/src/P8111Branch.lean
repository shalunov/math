import P8111Family

/-! Assemble the answer at a safe finish stem independently of whether the full history remains safe. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Positive
universe u
variable {M : Model.{u}}
open Classical Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Branch (c : ClosedPayoff T P) (k : N M) (s h z a Q w f B F X G b R J : M.obj) : Prop where
  reply_cut : cut h (reply k) = f
  finish_cut : cut h (finish k) = b
  even : depth T b = ev (S k)
  parity : ∀ i : N M, (Turn True (plus (depth T b) i) ↔ Turn True i) ∧
    (Turn False (plus (depth T b) i) ↔ Turn False i)
  ready : Ready T P k Q b B F X G
  cert : Success T P Q b R
  reply_legal : M.mem (read M h (reply k).v) T.alphabet ∧
    M.mem (snoc f (reply k) (read M h (reply k).v)) Q ∧
    M.mem (snoc w (reply k) (M.ordered (read M h (reply k).v) R)) (arena c k).nodes
  family : Family c k s z a Q w f b X R J
  exact_domain : M.mem h (domain T b R) ↔ Clear T k X h
  lift : Clear T k X h → Lifted c k s z a Q w f b R h (read M J h)

theorem branch_at (d : Fixed.Shared c k s h z a Q w f) (r : Region T P Q B F X G)
    (u : M.mem h Q) (l : finish k ≤ depth T h) (m : Fixed.Matched k h a)
    (safe : Clear T k X (cut h (finish k))) :
    let b := cut h (finish k)
    let R := defense T k Q b X
    Branch c k s h z a Q w f B F X G b R (lifts T k w b R) := by
  obtain ⟨j,o⟩ := prepare d r u l m safe
  have v := r.tree.sub _ u
  have q := initial v l
  have a := j.family o
  have ok := (a.allowed h).trans
    (show (M.mem h Q ∧ Below T (cut h (finish k)) h ∧ Clear T k X h) ↔ Clear T k X h from
      ⟨fun e => e.2.2,fun e => ⟨u,q,e⟩⟩)
  exact ⟨d.matched.mp m,rfl,j.length.trans (finish_even k),j.parity,j,o.success,
    o.actual v q,a,ok,fun e => a.lookup _ (ok.mpr e)⟩

theorem safe_lift (d : Fixed.Shared c k s h z a Q w f) (r : Region T P Q B F X G)
    (u : M.mem h Q) (l : finish k ≤ depth T h) (m : Fixed.Matched k h a)
    (safe : Clear T k X h) :
    let b := cut h (finish k)
    let R := defense T k Q b X
    let J := lifts T k w b R
    Branch c k s h z a Q w f B F X G b R J ∧
    M.mem h (domain T b R) ∧ Lifted c k s z a Q w f b R h (read M J h) := by
  have y := branch_at d r u l m (safe.initial (r.tree.sub _ u) l)
  exact ⟨y,y.exact_domain.mpr safe,y.lift safe⟩

end IU8111DC.TreeGame.Challenge.Positive
