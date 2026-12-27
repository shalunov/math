import P8111Run

/-! Finite readback with uniqueness only after fixing the enlarged short history and answer. -/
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


structure Lifted (c : ClosedPayoff T P) (k : N M) (s z a Q w f b R h y : M.obj) : Prop where
  long : finish k ≤ depth T h
  announced : Fixed.Announcement c k s (cut h (ask k)) z a Q w f
  matched : Fixed.Matched k h a
  stem : cut h (reply k) = f
  finish_cut : cut h (finish k) = b
  raw : b = snoc f (reply k) (read M h (reply k).v)
  success : Success T P Q b R
  answer : Rule T P k (reply k) Q b R
  graph : Exact M (depth T h).v (row T k w b R h) y
  legal : M.mem y (arena c k).nodes
  run : Run T P k (depth T h) y
  length : depth (arena c k) y = depth T h
  projects : read M (projectionGraph T P k) y = h
  raw_view : ∀ i, i ≤ depth T h → plain y i = cut h i
  ask_node : cut y (ask k) = z
  chosen : read M y (ask k).v = read M s z
  short : cut y (reply k) = w
  reply_letter : read M y (reply k).v = M.ordered (read M h (reply k).v) R
  middle : cut y (finish k) = medium T k w b R
  mark : M.mem (cut y (finish k)) (positive T P k)
  fixed : carried T y (finish k) = R
  after : ∀ i, finish k ≤ i → i ≤ depth T h → carried T y i = residual T R (cut h i)
  tail : ∀ i, finish k ≤ i → i < depth T h →
    read M y i.v = M.ordered (read M h i.v) (residual T R (cut h (S i)))
  only_rule : ∀ i, finish k ≤ i → i < depth T h → ∀ A,
    Rule T P k i (carried T y i) (cut h (S i)) A ↔ A = residual T R (cut h (S i))
  unique : ∀ Y, Run T P k (depth T h) Y → read M (projectionGraph T P k) Y = h →
    cut Y (reply k) = w → carried T Y (finish k) = R → Y = y

theorem Origin.lifted (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) :
    Lifted c k s z a Q w f b R h (word T k w b R h) := by
  obtain ⟨d,mh,eq,fc,raw,_⟩ := o.extends_reply (o.pruned.sub _ u) v
  obtain ⟨sh,ask',read',resp⟩ := o.short u v
  have r := o.run u v
  have mid := o.at_finish u v
  refine ⟨o.long v,d,mh,eq,fc,raw,o.success,o.answered.rule,exact_word _ _ _ _ _ _,r.node,r,r.1.length,
    o.projects u v,fun _ l => o.plain_eq u v l,ask',read',sh,resp,mid,?_,o.carried_finish v,
    fun _ l e => o.carried_eq v l e,fun _ l e => after w b R l e,fun _ l e => o.tail_rule u v l e,?_⟩
  · rw [mid]; exact o.answered.mark
  intro Y q e j a
  exact Negative.fixed_unique q r e (o.projects u v) (j.trans sh.symm)
    (a.trans (o.carried_finish v).symm)

theorem Lifted.truncate {Y : M.obj} (d : Lifted c k s z a Q w f b R g y)
    (e : Lifted c k s z a Q w f b R h Y) (l : Below T g h) :
    cut Y (depth T g) = y := by
  have u := e.run.shorten l.1
  have v : Agrees (cut Y (depth T g)) Y (depth T g) := fun _ j => cut_get _ j
  have j := d.long
  apply d.unique _ u
  · rw [project_read u,agree_plain v (refl _),e.raw_view _ l.1,l.2]
  · rw [e.run.1.cut_cut (sub_of_le l.1) (ll (le_of_lt (later k)) j),e.short]
  rw [agree_carried v T j,e.fixed]

end IU8111DC.TreeGame.Challenge.Positive
