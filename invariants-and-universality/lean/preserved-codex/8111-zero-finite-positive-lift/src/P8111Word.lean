import P8111Medium

/-! Internally finite words with the fixed successful answer and residual labels over R. -/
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


def row (T : Tree M) (k : N M) (w b R h x : M.obj) :=
  if M.mem x (finish k).v then read M (medium T k w b R) x
  else M.ordered (read M h x) (residual T R (cut h (S (asN M x))))

def word (T : Tree M) (k : N M) (w b R h : M.obj) :=
  draw M (depth T h).v (row T k w b R h)

theorem rowD (T : Tree M) (k : N M) (w b R : M.obj) (t : V C u) (r : V C v) :
    V C (fun j => row T k w b R (u j) (v j)) :=
  V.ite (r.mem (V.const (finish k).v)) ((V.const (medium T k w b R)).rd r)
    ((t.rd r).ord (resD T (V.const R) (cutD t (Num.norm r).s)))

theorem wordD (T : Tree M) (k : N M) (w b R : M.obj) (t : V C u) :
    V C (fun j => word T k w b R (u j)) :=
  drawD (F:=fun j => row T k w b R (u j)) (depthD T t).v
    (rowD T k w b R t.up (V.last C))

theorem exact_word (T : Tree M) (k : N M) (w b R h : M.obj) :
    Exact M (depth T h).v (row T k w b R h) (word T k w b R h) :=
  draw_spec _ (rowD T k w b R (V.const _) (V.root M))

theorem before (w b R : M.obj) (l : finish k ≤ depth T h) :
    Agrees (word T k w b R h) (medium T k w b R) (finish k) := by
  intro i e
  rw [(exact_word _ _ _ _ _ _).get (tll e l),row,ite_eq_left (show M.mem i.v (finish k).v from e)]

theorem after (w b R : M.obj) (l : finish k ≤ n) (e : n < depth T h) :
    read M (word T k w b R h) n.v =
      M.ordered (read M h n.v) (residual T R (cut h (S n))) := by
  rw [(exact_word _ _ _ _ _ _).get e,row,ite_eq_right (show ¬M.mem n.v (finish k).v from nlt l),asN_v]

theorem Origin.long (o : Origin c k s z a Q w f b R) (v : Below T b h) : finish k ≤ depth T h :=
  by rw [← o.length]; exact v.1

theorem Origin.maps (o : Origin c k s z a Q w f b R) (u : M.mem h R) :
    Maps M (depth T h).v (alphabet T) (word T k w b R h) := by
  apply (exact_word _ _ _ _ _ _).maps
  intro x e
  unfold row
  split
  · exact o.answered.run.1.2 _ ‹_›
  exact pair_letter ((finite_node (T:=T) (o.pruned.sub _ u)).2 x e)
    (fun _ t => o.pruned.sub _ (res_sub _ _ _ _ t))

theorem Origin.at_finish (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) :
    cut (word T k w b R h) (finish k) = medium T k w b R := by
  apply ((o.maps u).clip (sub_of_le (o.long v))).extN o.answered.run.1
  intro i t
  rw [clip_get _ t,before w b R (o.long v) i t]

theorem Origin.plain_eq (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) (l : n ≤ depth T h) :
    plain (word T k w b R h) n = cut h n := by
  apply (plain_map (o.maps u) (sub_of_le l)).extN
    ((finite_node (T:=T) (o.pruned.sub _ u)).clip (sub_of_le l))
  intro i e
  rw [plain_get _ e,clip_get _ e]
  rcases split_lt i (finish k) with j|j
  · rw [before w b R (o.long v) i j,← plain_get _ j,o.answered.raw_view,
      Negative.prefix_read v (by rw [o.length]; exact j)]
  rw [after w b R j (tll e l),fst_pair]

end IU8111DC.TreeGame.Challenge.Positive
