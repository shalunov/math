import N8111Origin

/-! The actual strategy-selected short prefix and the specific negative response in the enlarged arena. -/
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


structure Answered (c : ClosedPayoff T P) (k : N M) (s z Q w b : M.obj) : Prop where
  selected : w = snoc z (ask k) (read M s z)
  asked : cut w (ask k) = z
  raw : M.mem (cut b (finish k)) Q
  failure : Failure T P Q (cut b (finish k)) (cert T b)
  rule : Rule T P k (reply k) Q (cut b (finish k)) (cert T b)
  letter : M.mem (response T k b) (arena c k).alphabet
  legal : M.mem (medium T k w b) (arena c k).nodes
  run : Run T P k (finish k) (medium T k w b)
  length : depth (arena c k) (medium T k w b) = finish k
  short : cut (medium T k w b) (reply k) = w
  raw_view : plain (medium T k w b) (finish k) = cut b (finish k)
  readback : read M (projectionGraph T P k) (medium T k w b) = cut b (finish k)
  offer : carried T (medium T k w b) (reply k) = Q
  carried_set : carried T (medium T k w b) (finish k) = cert T b
  branch : M.mem (medium T k w b) (negative T P k)

theorem Origin.answered (o : Origin c k s z a Q w f m b) : Answered c k s z Q w b := by
  have d := o.announced
  have zmap := finite_node (T:=arena c k) ((turns_iff _ _ _ _).mp d.domain).1
  rw [d.length] at zmap
  have wmap := finite_node (T:=arena c k) d.next_node
  rw [d.next_length] at wmap
  have r := d.second.1.closed _ o.inQ _ o.long
  have u := (finite_node (T:=T) o.found.legal).2 _ (tll (later k) o.long)
  have e : M.mem (medium T k w b) (arena c k).nodes := by
    unfold medium response
    rw [d.reply_iff,← o.medium_raw]
    exact ⟨u,r,.inl o.failure⟩
  have l : M.mem (response T k b) (alphabet T) := pair_letter u (res_sub T T.nodes b)
  have len : depth (arena c k) (medium T k w b) = finish k := (wmap.snoc_map l).length
  have run := (arena_iff c k _).mp e
  rw [len] at run
  have ag : Agrees (medium T k w b) w (reply k) := fun _ j => snoc_old _ _ j
  have q := (agree_carried ag T (refl _)).trans d.next_carried
  have p : plain (medium T k w b) (finish k) = cut b (finish k) := by
    have h : Maps M (reply k).v (alphabet T) w := wmap
    unfold medium response
    change plain _ (S (reply k)) = _
    rw [plain_snoc h u (show M.sub (cert T b) T.nodes from res_sub T T.nodes b),d.next_plain,o.medium_raw]
  have rb : carried T (medium T k w b) (finish k) = cert T b := by
    change carried T (snoc w (reply k) _) (S (reply k)) = _
    rw [carried_s,snoc_last,response,snd_pair]
  refine ⟨by rw [d.chosen,d.successor],?_,r,o.failure,
    (rule_reply _ _ _ _ _ _).mpr ⟨r,.inl o.failure⟩,l,e,run,len,wmap.drop_snoc l,
    p,(project_read run).trans p,q,rb,(negative_iff _ _ _ _).mpr ⟨run,?_⟩⟩
  · rw [d.successor]
    exact zmap.drop_snoc (pair_letter d.legal d.announced)
  rw [No,q,p,rb]
  exact o.failure

end IU8111DC.TreeGame.Challenge.Negative
