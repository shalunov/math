import N8111Raw

/-! After the fixed response, every move carries precisely the residual forced by the ordinary transition rule. -/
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


theorem Origin.tail_rule (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) (r : finish k ≤ n) (l : n < depth T h) (R : M.obj) :
    Rule T P k n (carried T (word T k w b h) n) (cut h (S n)) R ↔
      R = residual T (cert T b) (cut h (S n)) := by
  have j := Sle.mpr l
  have step := ordered_cuts u (le_of_lt (next n)) j
  have x : M.sub (cert T b) T.nodes := res_sub _ _ _
  have y : M.mem (cut h (S n)) (cert T b) := in_cert u v j
  have d : n ≠ reply k := (ne_of_lt (tll (later k) r)).symm
  have e : n ≠ ask k := (ne_of_lt (tll (trans (earlier k) (later k)) r)).symm
  have g := (mem_res T (cert T b) (cut h n) (cut h (S n))).mpr ⟨y,.inl step⟩
  rw [rule_plain e d,o.carried_eq u v r (le_of_lt l),and_iff_right g,res_nested x (x _ y) step]

theorem Origin.run (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    Run T P k (depth T h) (word T k w b h) := by
  refine ⟨o.maps u,fun i l => ?_⟩
  rcases split_lt i (finish k) with r|r
  · exact inherit_at (o.answered.run.2 _ r) (word_before w b (ll o.long v.1)) r
  have t : Rule T P k i (carried T (word T k w b h) i)
      (plain (word T k w b h) (S i)) (carried T (word T k w b h) (S i)) := by
    rw [o.plain_eq u v (Sle.mpr l),o.tail_rule u v r l]
    exact o.carried_eq u v (ll r (le_of_lt (next i))) (Sle.mpr l)
  exact ⟨t,rule_retains (o.state u v r (le_of_lt l)) t⟩

theorem Origin.projects (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    read M (projectionGraph T P k) (word T k w b h) = h := by
  rw [project_read (o.run u v),o.plain_eq u v (refl _),(finite_node (T:=T) u).cut_self]

theorem Origin.shorter (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) (r : n ≤ finish k) :
    cut (word T k w b h) n = cut (medium T k w b) n := by
  rw [← (o.maps u).cut_cut (sub_of_le (ll o.long v.1)) r,o.at_finish u v]

theorem Origin.short (o : Origin c k s z a Q w f m b)
    (u : M.mem h T.nodes) (v : Below T b h) :
    cut (word T k w b h) (reply k) = w ∧
    cut (word T k w b h) (ask k) = z ∧
    read M (word T k w b h) (ask k).v = read M s z ∧
    read M (word T k w b h) (reply k).v = M.ordered (read M h (reply k).v) (cert T b) := by
  have d := o.answered
  have e := (o.shorter u v (le_of_lt (later k))).trans d.short
  have h' := (o.maps u).cut_cut (sub_of_le (ll (le_of_lt (later k)) (ll o.long v.1)))
    (le_of_lt (earlier k))
  rw [e,d.asked] at h'
  refine ⟨e,h'.symm,?_,?_⟩
  · rw [← cut_get _ (earlier k),e,d.selected,snoc_last]
  rw [word_before w b (ll o.long v.1) _ (later k),medium,snoc_last,response,
    prefix_read v (tll (later k) o.long)]

end IU8111DC.TreeGame.Challenge.Negative
