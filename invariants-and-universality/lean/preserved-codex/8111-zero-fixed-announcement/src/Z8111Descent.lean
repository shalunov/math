import Z8111Control

/-! A local decrease only uses the actual move at the present node. Model induction propagates entry until the first hit. -/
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


theorem Active.not_hit (d : Active T P k X g) (v : M.mem g T.nodes) :
    ¬M.mem g (missing T P) := fun h => d.2 (Seen.current v d.1.start h)

theorem Active.at_cut (d : Active T P k X g) (v : M.mem g T.nodes)
    (e : reply k ≤ n) (u : M.mem (cut g n) X) (b : n ≤ m) (l : m ≤ depth T g) :
    Active T P k X (cut g m) := by
  refine ⟨(Seen.on_cut v l).mpr ⟨n,e,b,u⟩,fun w => ?_⟩
  obtain ⟨i,j,h,t⟩ := (Seen.on_cut v l).mp w
  exact d.2 ⟨i,j,ll h l,t⟩

theorem Control.one (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (a : Active T P k X g)
    (b : M.mem g X) (u : M.mem x T.alphabet)
    (h : M.mem (snoc g (depth T g) x) (kept T P k Q f X t)) :
    Lower M X G g (snoc g (depth T g) x) := by
  have nh : ¬ M.mem g (goals (d.tree.res d.at_stem).tree (missing T P)) :=
    fun m => a.not_hit (d.original.sub _ v) ((goals_iff _ _ _).mp m).2
  by_cases turn : Turn False (depth T g)
  · have j : M.mem g (turns (d.tree.res d.at_stem).tree False M.omega) :=
      (turns_iff _ _ _ _).mpr ⟨d.pruning.sub _ v,turn,(depth T g).ok⟩
    rw [((step d.tree v u).mp h).2 a turn]
    exact (d.selected.at_turn j).2 b nh
  exact ((d.stable.lower b nh).resolve_left (fun l => turn l.1)).2 x ⟨u,d.pruning.sub _ h⟩

theorem Control.finite_step (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (l : m < depth T g)
    (a : Active T P k X (cut g m)) (b : M.mem (cut g m) X) :
    Lower M X G (cut g m) (cut g (S m)) := by
  have j := d.original.sub _ v
  have h := finite_node (T:=T) j
  have e := d.original.closed _ v _ (Sle.mpr l)
  have sp := h.split (sub_of_le (Sle.mpr l))
  rw [sp] at e ⊢
  have len := dcut j (le_of_lt l)
  have w := d.original.closed _ v _ (le_of_lt l)
  have ex : M.mem (snoc (cut g m) (depth T (cut g m)) (read M g m.v)) (kept T P k Q f X t) :=
    by rwa [len]
  have k := d.one w a b (h.2 _ l) ex
  rwa [len] at k

theorem Control.inside (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (a : Active T P k X g) : M.mem g X := by
  obtain ⟨n,e,b,u⟩ := a.1
  have j := d.original.sub _ v
  have all (i : N M) : n ≤ i → i ≤ depth T g → M.mem (cut g i) X := by
    apply D.ind (r:=fun m => n ≤ m → m ≤ depth T g → M.mem (cut g m) X) _ _ _ i
    · let m := Num.norm (V.root M)
      exact ((Num.const n).le m).imp ((m.le (Num.const (depth T g))).imp
        ((cutD (V.const g) m).mem (V.const X)))
    · intro l _
      exact (anti l (zle _)) ▸ u
    intro m ih l h
    rcases l with l|l
    · exact l ▸ u
    have q := ltS.mp l
    have r := Sle.mp h
    have o := le_of_lt r
    exact (d.finite_step v r (a.at_cut j e u q o) (ih q o)).1
  have r := all _ b (refl _)
  rwa [(finite_node (T:=T) j).cut_self] at r

theorem Control.drop (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (a : Active T P k X g)
    (u : M.mem x T.alphabet) (h : M.mem (snoc g (depth T g) x) (kept T P k Q f X t)) :
    Lower M X G g (snoc g (depth T g) x) :=
  d.one v a (d.inside v a) u h

end IU8111DC.TreeGame.Challenge.Fixed
