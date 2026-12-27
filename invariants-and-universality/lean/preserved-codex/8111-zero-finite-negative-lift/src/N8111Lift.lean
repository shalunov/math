import N8111Unique

/-! Terminal readback on an individual finite history. The negative partition applies at finish, even if the lifted word is longer. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Lifted (c : ClosedPayoff T P) (k : N M) (s z a Q w f : M.obj)
    (m : N M) (b h y : M.obj) : Prop where
  announced : Announcement c k s (cut h (ask k)) z a Q w f
  matched : Fixed.Matched k h a
  stem : cut h (reply k) = f
  raw : cut h (finish k) = snoc f (reply k) (read M h (reply k).v)
  least : Machine.Smallest (Candidate T P k h) m
  index : first T P k h = m
  selected : witness T P k h = b
  prefix_eq : cut h m = b
  failure : Failure T P Q (cut h (finish k)) (cert T b)
  answer : Rule T P k (reply k) Q (cut h (finish k)) (cert T b)
  reply_eq : response T k b = M.ordered (read M h (reply k).v) (cert T b)
  graph : Exact M (depth T h).v (row T k w b h) y
  legal : M.mem y (arena c k).nodes
  run : Run T P k (depth T h) y
  length : depth (arena c k) y = depth T h
  projects : read M (projectionGraph T P k) y = h
  raw_view : ∀ i, i ≤ depth T h → plain y i = cut h i
  ask_node : cut y (ask k) = z
  chosen : read M y (ask k).v = read M s z
  short : cut y (reply k) = w
  reply_letter : read M y (reply k).v = M.ordered (read M h (reply k).v) (cert T b)
  middle : cut y (finish k) = medium T k w b
  branch : M.mem (cut y (finish k)) (negative T P k)
  fixed : carried T y (finish k) = cert T b
  after : ∀ i, finish k ≤ i → i ≤ depth T h →
    carried T y i = residual T (cert T b) (cut h i)
  tail : ∀ i, finish k ≤ i → i < depth T h →
    read M y i.v = M.ordered (read M h i.v) (residual T (cert T b) (cut h (S i)))
  only_rule : ∀ i, finish k ≤ i → i < depth T h → ∀ R,
    Rule T P k i (carried T y i) (cut h (S i)) R ↔ R = residual T (cert T b) (cut h (S i))
  unique : ∀ Y, Run T P k (depth T h) Y → read M (projectionGraph T P k) Y = h →
    cut Y (reply k) = w → carried T Y (finish k) = cert T b → Y = y

theorem Origin.lifted (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    Lifted c k s z a Q w f m b h (word T k w b h) := by
  obtain ⟨d,mh,eq,raw,fail,res⟩ := o.on_extension u v
  obtain ⟨j,g⟩ := o.found.stable u v
  obtain ⟨sh,ask',read',resp⟩ := o.short u v
  have r := o.run u v
  have mid := o.at_finish u v
  refine ⟨d,mh,eq,raw,o.found.smallest u v,j,g,o.found.cut_eq v,fail,?_,res,
    exact_word _ _ _ _ _,r.node,r,r.1.length,o.projects u v,fun _ l => o.plain_eq u v l,
    ask',read',sh,resp,mid,?_,o.carried_finish v,fun _ l e => o.carried_eq u v l e,
    fun _ l e => word_after w b l e,fun _ l e => o.tail_rule u v l e,fun _ => o.unique u v⟩
  · rw [prefix_cut u v o.long]
    exact o.answered.rule
  rw [mid]
  exact o.answered.branch

end IU8111DC.TreeGame.Challenge.Negative
