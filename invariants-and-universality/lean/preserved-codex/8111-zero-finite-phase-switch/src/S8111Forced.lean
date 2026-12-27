import S8111Induction

/-! A retrospective finite observation inside an existing committed lift. Before b, the full-tree residual of b forces its next raw letter. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Phase
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H L J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem forced_raw (v : M.mem h T.nodes) (l : Below T b h) (e : n < depth T b)
    (a : M.mem x T.alphabet) (u : M.mem (snoc (cut h n) n x) (Negative.cert T b)) :
    x = read M h n.v := by
  have p := T.closed _ v _ (le_of_lt (tll e l.1))
  have g := finite_node (T:=T) p
  rw [dcut v (le_of_lt (tll e l.1))] at g
  have d : depth T (snoc (cut h n) n x) = S n := (g.snoc_map a).length
  have r := Reachability.forced_prefix (full_pruned T) u (by rw [d]; exact Sle.mpr e)
  rw [d] at r
  have eq := congrArg (fun w => read M w n.v) r
  rw [snoc_last,cut_get _ (next n)] at eq
  exact eq.symm.trans (Negative.prefix_read l e).symm

theorem at_cut (r : Run T P k (depth T h) y)
    (v : read M (projectionGraph T P k) y = h)
    (l : finish k ≤ n) (e : n ≤ depth T h) (a : carried T y (finish k) = R) :
    Run T P k n (cut y n) ∧ plain (cut y n) n = cut h n ∧
    carried T (cut y n) (finish k) = R := by
  have m : Agrees (cut y n) y n := fun _ t => cut_get _ t
  exact ⟨r.shorten e,(agree_plain m (refl _)).trans (Negative.run_plain r v e),
    (agree_carried m T l).trans a⟩

theorem Setup.forced (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h T.nodes) (j : Below T f h) (o : Locked T P k Q h)
    (l : finish k ≤ n) (e : n < Negative.first T P k h) :
    let b := Negative.witness T P k h
    let y := noWord T P k w h
    (∀ x, M.mem x T.alphabet → M.mem (snoc (cut h n) n x) (Negative.cert T b) →
      x = read M h n.v) ∧
    (Turn True n → raw M s (cut y n) = read M h n.v ∧
      read M s (cut y n) = read M y n.v) := by
  have y := (d.no v j o).2.2.2
  obtain ⟨len,r,_⟩ := Negative.witness_spec v o.1
  rw [← len] at e
  have z := tll e r.1
  refine ⟨fun _ a u => forced_raw v r e a u,fun turn => ?_⟩
  obtain ⟨run,pl,ans⟩ := at_cut y.run y.projects l (le_of_lt z) y.fixed
  obtain ⟨a,_,u,w,_⟩ := selected_step d.strategy run l turn ans
  rw [pl] at u w
  have g := forced_raw v r e a u
  refine ⟨g,?_⟩
  have b := (finite_node (T:=T) v).split (sub_of_le (Sle.mpr z))
  rw [w,g,← b,y.tail _ l z]

end IU8111DC.TreeGame.Challenge.Phase
