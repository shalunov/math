import P8111Origin

/-! The concrete strategy announcement followed by the certified positive letter. -/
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


structure Answered (c : ClosedPayoff T P) (k : N M) (s z Q w b R : M.obj) : Prop where
  selected : w = snoc z (ask k) (read M s z)
  asked : cut w (ask k) = z
  raw : M.mem b Q
  success : Success T P Q b R
  rule : Rule T P k (reply k) Q b R
  letter : M.mem (response T k b R) (arena c k).alphabet
  legal : M.mem (medium T k w b R) (arena c k).nodes
  run : Run T P k (finish k) (medium T k w b R)
  length : depth (arena c k) (medium T k w b R) = finish k
  short : cut (medium T k w b R) (reply k) = w
  raw_view : plain (medium T k w b R) (finish k) = b
  readback : read M (projectionGraph T P k) (medium T k w b R) = b
  offer : carried T (medium T k w b R) (reply k) = Q
  carried_set : carried T (medium T k w b R) (finish k) = R
  mark : M.mem (medium T k w b R) (positive T P k)

theorem Origin.answered (o : Origin c k s z a Q w f b R) : Answered c k s z Q w b R := by
  have d := o.announced
  have zmap := finite_node (T:=arena c k) ((turns_iff _ _ _ _).mp d.domain).1
  rw [d.length] at zmap
  have wmap := finite_node (T:=arena c k) d.next_node
  rw [d.next_length] at wmap
  have u := (finite_node (T:=T) o.legal).2 (reply k).v
    (show reply k < depth T b by rw [o.length]; exact later _)
  have e : M.mem (medium T k w b R) (arena c k).nodes := by
    unfold medium response
    rw [d.reply_iff,← o.raw]
    exact ⟨u,o.inQ,.inr o.success⟩
  have l : M.mem (response T k b R) (alphabet T) := pair_letter u o.pruned.sub
  have len : depth (arena c k) (medium T k w b R) = finish k := (wmap.snoc_map l).length
  have run := (arena_iff c k _).mp e
  rw [len] at run
  have ag : Agrees (medium T k w b R) w (reply k) := fun _ j => snoc_old _ _ j
  have q := (agree_carried ag T (refl _)).trans d.next_carried
  have p : plain (medium T k w b R) (finish k) = b := by
    have h : Maps M (reply k).v (alphabet T) w := wmap
    unfold medium response
    change plain _ (S (reply k)) = _
    rw [plain_snoc h u o.pruned.sub,d.next_plain,← o.raw]
  have rb : carried T (medium T k w b R) (finish k) = R := by
    change carried T (snoc w (reply k) _) (S (reply k)) = _
    rw [carried_s,snoc_last,response,snd_pair]
  refine ⟨by rw [d.chosen,d.successor],?_,o.inQ,o.success,
    (rule_reply _ _ _ _ _ _).mpr ⟨o.inQ,.inr o.success⟩,l,e,run,len,wmap.drop_snoc l,
    p,(project_read run).trans p,q,rb,(positive_iff _ _ _ _).mpr ⟨run,?_⟩⟩
  · rw [d.successor]
    exact zmap.drop_snoc (pair_letter d.legal d.announced)
  rw [Yes,q,p,rb]
  exact o.success

theorem Origin.actual (o : Origin c k s z a Q w f b R)
    (u : M.mem h T.nodes) (v : Below T b h) :
    M.mem (read M h (reply k).v) T.alphabet ∧
    M.mem (snoc f (reply k) (read M h (reply k).v)) Q ∧
    M.mem (snoc w (reply k) (M.ordered (read M h (reply k).v) R)) (arena c k).nodes := by
  have e := (o.extends_reply u v).2.2.2.2
  rw [← e.1,← e.2]
  exact ⟨(finite_node (T:=T) u).2 _ (tll (later k) (by rw [← o.length]; exact v.1)),
    o.inQ,o.answered.legal⟩

end IU8111DC.TreeGame.Challenge.Positive
