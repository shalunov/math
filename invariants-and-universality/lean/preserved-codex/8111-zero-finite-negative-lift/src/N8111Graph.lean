import N8111Medium

/-! Replacement draws the enlarged word on the original internal length. Only the certified cone will be used as a lift domain. -/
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


def row (T : Tree M) (k : N M) (w b h x : M.obj) :=
  if M.mem x (finish k).v then read M (medium T k w b) x
  else M.ordered (read M h x) (residual T (cert T b) (cut h (S (asN M x))))

def word (T : Tree M) (k : N M) (w b h : M.obj) :=
  draw M (depth T h).v (row T k w b h)

theorem rowD (T : Tree M) (k : N M) (w b : M.obj) (h' : V C u) (x' : V C v) :
    V C (fun y => row T k w b (u y) (v y)) :=
  V.ite (x'.mem (V.const (finish k).v)) ((V.const (medium T k w b)).rd x')
    ((h'.rd x').ord (resD T (V.const _) (cutD h' (Num.norm x').s)))

theorem wordD (T : Tree M) (k : N M) (w b : M.obj) (h' : V C u) :
    V C (fun y => word T k w b (u y)) :=
  drawD (F:=fun y => row T k w b (u y)) (depthD T h').v
    (rowD T k w b h'.up (V.last C))

theorem exact_word (T : Tree M) (k : N M) (w b h : M.obj) :
    Exact M (depth T h).v (row T k w b h) (word T k w b h) :=
  draw_spec _ (rowD T k w b (V.const _) (V.root M))

theorem word_before (w b : M.obj) (l : finish k ≤ depth T h) :
    Agrees (word T k w b h) (medium T k w b) (finish k) := by
  intro i e
  rw [(exact_word _ _ _ _ _).get (tll e l),row,ite_eq_left (show M.mem i.v (finish k).v from e)]

theorem word_after {i' : N M} (w b : M.obj) (l : finish k ≤ i') (e : i' < depth T h) :
    read M (word T k w b h) i'.v =
      M.ordered (read M h i'.v) (residual T (cert T b) (cut h (S i'))) := by
  rw [(exact_word _ _ _ _ _).get e,row,ite_eq_right (show ¬M.mem i'.v (finish k).v from nlt l),asN_v]

theorem Origin.maps (o : Origin c k s z a Q w f m b) (u : M.mem h T.nodes) :
    Maps M (depth T h).v (alphabet T) (word T k w b h) := by
  apply (exact_word _ _ _ _ _).maps
  intro x e
  unfold row
  split
  · exact o.answered.run.1.2 _ ‹_›
  exact pair_letter ((finite_node (T:=T) u).2 x e)
    (fun _ a => res_sub T T.nodes b _ (res_sub _ _ _ _ a))

theorem Origin.at_finish (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    cut (word T k w b h) (finish k) = medium T k w b := by
  have l := ll o.long v.1
  apply ((o.maps u).clip (sub_of_le l)).extN o.answered.run.1
  intro i t
  rw [clip_get _ t,word_before w b l i t]

end IU8111DC.TreeGame.Challenge.Negative
