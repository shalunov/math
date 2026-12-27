import Z8111Guard

/-! Exact one-step readback and pruning on the retained residual. The selected move is required only at active False turns. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Fixed
universe u
variable {M : Model.{u}}
open Classical
open Reachability
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {b e : Γ → M.obj} {i j : Γ → N M}
variable {T L : Tree M} {B F G H P Q R U W X a f g h p s t w x y z : M.obj} {k n m l : N M}
variable {c : ClosedPayoff T P}


def Permits (T : Tree M) (P : M.obj) (k : N M) (X t g x : M.obj) :=
  Active T P k X g → Turn False (depth T g) → x = read M t g

theorem Guarded.snoc_iff (d : Guarded T P k X t g) (v : M.mem g T.nodes)
    (u : M.mem x T.alphabet) :
    Guarded T P k X t (snoc g (depth T g) x) ↔ Permits T P k X t g x := by
  have h := finite_node (T:=T) v
  have e := h.snoc_map u
  have m : depth T (snoc g (depth T g) x) = S (depth T g) := e.length
  constructor
  · intro a
    have j := a (depth T g) (by rw [m]; exact next _)
    rw [h.drop_snoc u,snoc_last] at j
    exact j
  intro a i b
  rw [m] at b
  rcases ltS.mp b with eq|l
  · rw [eq,h.drop_snoc u,snoc_last]
    exact a
  rw [← e.cut_cut (sub_of_le (le_of_lt (next (depth T g)))) (le_of_lt l),
    h.drop_snoc u,snoc_old _ _ l]
  exact d _ l

theorem step (q : Pruned T Q) (v : M.mem g (kept T P k Q f X t))
    (u : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (kept T P k Q f X t) ↔
      M.mem (snoc g (depth T g) x) (residual T Q f) ∧ Permits T P k X t g x := by
  obtain ⟨w,a⟩ := (kept_iff _ _ _ _ _ _ _ _).mp v
  rw [kept_iff,a.snoc_iff (q.sub _ (res_sub _ _ _ _ w)) u]

theorem step_after (q : Pruned T Q) (v : M.mem g (kept T P k Q f X t))
    (b : Below T f g) (u : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (kept T P k Q f X t) ↔
      M.mem (snoc g (depth T g) x) Q ∧ Permits T P k X t g x := by
  rw [step q v u,residual_move q ((kept_iff _ _ _ _ _ _ _ _).mp v).1 b u]

theorem stem_agreement (q : Pruned T Q) (v : M.mem f Q) (l : depth T f = reply k)
    (P X t : M.obj) (e : n ≤ depth T f) :
    M.mem (cut f n) (kept T P k Q f X t) := by
  have a := q.sub _ v
  have d := q.res v
  refine (kept_iff _ _ _ _ _ _ _ _).mpr ⟨d.closed f (res_self v q) _ e,?_⟩
  exact through_stem (T.closed _ a _ e) (by rw [dcut a e,← l]; exact e) _ _ _

theorem pruned (q : Pruned T Q) (a : M.mem f Q)
    (s' : Strategy (q.res a).tree False t) (P : M.obj) (k : N M) (X : M.obj) :
    Pruned (q.res a).tree (kept T P k Q f X t) := by
  have r := q.res a
  refine ⟨fun _ h => ((kept_iff _ _ _ _ _ _ _ _).mp h).1,?_,?_,?_⟩
  · refine (kept_iff _ _ _ _ _ _ _ _).mpr ⟨r.root,?_⟩
    exact through_stem T.root (by
      rw [show depth T M.empty = 0 from (root_map M T.alphabet).length]
      exact zle _) _ _ _
  · intro g d i e
    obtain ⟨v,h⟩ := (kept_iff _ _ _ _ _ _ _ _).mp d
    exact (kept_iff _ _ _ _ _ _ _ _).mpr ⟨r.closed g v i e,h.initial (r.sub _ v) e⟩
  intro g d
  have v := ((kept_iff _ _ _ _ _ _ _ _).mp d).1
  by_cases u : Active T P k X g ∧ Turn False (depth T g)
  · have b : M.mem g (turns (q.res a).tree False M.omega) :=
      (turns_iff _ _ _ _).mpr ⟨v,u.2,(depth T g).ok⟩
    have m : M.mem (read M t g) T.alphabet := s'.1.2 g b
    exact ⟨_,m,(step q d m).mpr ⟨s'.2 g b,fun _ _ => rfl⟩⟩
  obtain ⟨x,j,h⟩ := r.nextMove g v
  exact ⟨x,j,(step q d j).mpr ⟨h,fun w y => (u ⟨w,y⟩).elim⟩⟩

end IU8111DC.TreeGame.Challenge.Fixed
