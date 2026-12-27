import P8111Word

/-! Legality on the exact branch. Each post-finish prefix is in R by closure of the safe subtree. -/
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


theorem Origin.carried_finish (o : Origin c k s z a Q w f b R) (v : Below T b h) :
    carried T (word T k w b R h) (finish k) = R :=
  (agree_carried (before w b R (o.long v)) T (refl _)).trans o.answered.carried_set

theorem Origin.carried_eq (o : Origin c k s z a Q w f b R)
    (v : Below T b h) (r : finish k ≤ n) (l : n ≤ depth T h) :
    carried T (word T k w b R h) n = residual T R (cut h n) := by
  rcases r with r|r
  · subst n
    rw [o.carried_finish v,← o.length,v.2]
    exact (confined o.success.1.2.2.1).symm
  rcases casesN n with rfl|⟨i,rfl⟩
  · exact (lt0 _ r).elim
  rw [carried_s,after w b R (ltS.mp r) (Sle.mp l),snd_pair]

theorem Origin.tail_rule (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) (r : finish k ≤ n) (l : n < depth T h) (A : M.obj) :
    Rule T P k n (carried T (word T k w b R h) n) (cut h (S n)) A ↔
      A = residual T R (cut h (S n)) := by
  have j := Sle.mpr l
  have step := Negative.ordered_cuts (o.pruned.sub _ u) (le_of_lt (next n)) j
  have y := o.pruned.closed _ u _ j
  have d : n ≠ reply k := (ne_of_lt (tll (later k) r)).symm
  have e : n ≠ ask k := (ne_of_lt (tll (trans (earlier k) (later k)) r)).symm
  have g := (mem_res T R (cut h n) (cut h (S n))).mpr ⟨y,.inl step⟩
  rw [rule_plain e d,o.carried_eq v r (le_of_lt l),and_iff_right g,
    res_nested o.pruned.sub (o.pruned.sub _ y) step]

theorem Origin.run (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) : Run T P k (depth T h) (word T k w b R h) := by
  refine ⟨o.maps u,fun i l => ?_⟩
  rcases split_lt i (finish k) with r|r
  · exact inherit_at (o.answered.run.2 _ r) (before w b R (o.long v)) r
  have t : Rule T P k i (carried T (word T k w b R h) i)
      (plain (word T k w b R h) (S i)) (carried T (word T k w b R h) (S i)) := by
    rw [o.plain_eq u v (Sle.mpr l),o.tail_rule u v r l]
    exact o.carried_eq v (ll r (le_of_lt (next i))) (Sle.mpr l)
  have d : Pruned T (carried T (word T k w b R h) i) := by
    rw [o.carried_eq v r (le_of_lt l)]
    exact o.pruned.res (o.pruned.closed _ u _ (le_of_lt l))
  exact ⟨t,rule_retains d t⟩

theorem Origin.projects (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) :
    read M (projectionGraph T P k) (word T k w b R h) = h := by
  rw [project_read (o.run u v),o.plain_eq u v (refl _),(finite_node (T:=T) (o.pruned.sub _ u)).cut_self]

theorem Origin.short (o : Origin c k s z a Q w f b R)
    (u : M.mem h R) (v : Below T b h) :
    cut (word T k w b R h) (reply k) = w ∧
    cut (word T k w b R h) (ask k) = z ∧
    read M (word T k w b R h) (ask k).v = read M s z ∧
    read M (word T k w b R h) (reply k).v = M.ordered (read M h (reply k).v) R := by
  have d := o.answered
  have e := (o.maps u).cut_cut (sub_of_le (o.long v)) (le_of_lt (later k))
  rw [o.at_finish u v,d.short] at e
  have j := (o.maps u).cut_cut (sub_of_le (ll (le_of_lt (later k)) (o.long v)))
    (le_of_lt (earlier k))
  rw [← e,d.asked] at j
  refine ⟨e.symm,j.symm,?_,?_⟩
  · rw [← cut_get _ (earlier k),← e,d.selected,snoc_last]
  rw [before w b R (o.long v) _ (later k),medium,snoc_last]
  exact (o.extends_reply (o.pruned.sub _ u) v).2.2.2.2.2

end IU8111DC.TreeGame.Challenge.Positive
