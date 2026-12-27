import Z8111Freedom

/-! Descent is indexed from an arbitrary actual entry, with no strategy condition on the earlier play. -/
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


theorem Control.trace (d : Control T P k Q f B F X G t)
    (v : Body T (kept T P k Q f X t) p) :
    Body T Q p ∧ cut p (depth T f) = f :=
  (body_res (d.tree.sub _ d.at_stem) _ _).mp ⟨v.1,fun n => d.pruning.sub _ (v.2 n)⟩

theorem Control.path_drop (d : Control T P k Q f B F X G t)
    (v : Body T (kept T P k Q f X t) p) (a : Active T P k X (cut p n)) :
    Lower M X G (cut p n) (cut p (S n)) := by
  have u : M.mem (read M p n.v) T.alphabet := v.1.1.2 _ n.ok
  have j : M.mem (snoc (cut p n) (depth T (cut p n)) (read M p n.v))
      (kept T P k Q f X t) := by
    rw [v.1.depth_eq,← v.1.edge]
    exact v.2 _
  have e := d.drop (v.2 n) a u j
  rwa [v.1.depth_eq,← v.1.edge] at e

theorem seen_path (v : Path T p) (k : N M) (X : M.obj) (m : N M) :
    Seen T k X (cut p m) ↔ ∃ i : N M, reply k ≤ i ∧ i ≤ m ∧ M.mem (cut p i) X := by
  rw [Seen,v.depth_eq]
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  apply and_congr_right
  intro u
  rw [v.1.cut_cut (down _) u]

theorem Control.hit (d : Control T P k Q f B F X G t)
    (v : Body T (kept T P k Q f X t) p) (e : reply k ≤ n) (u : M.mem (cut p n) X) :
    ∃ m : N M, reply k ≤ m ∧ M.mem (cut p m) (missing T P) := by
  apply not_not.mp
  intro never
  have active (i : N M) : Active T P k X (cut p (plus n i)) := by
    refine ⟨(seen_path v.1 _ _ _).mpr ⟨n,e,leP _ _,u⟩,fun h => ?_⟩
    obtain ⟨j,r,_,x⟩ := (seen_path v.1 _ _ _).mp h
    exact never ⟨j,r,x⟩
  apply Reach.no_descent (f:=fun i => read M G (cut p (plus n i)))
    ((V.const G).rd (cutD (V.const p) ((Num.const n).add (Num.norm (V.root M)))))
  intro i
  rw [ps]
  exact (d.path_drop v (active i)).2

theorem Control.hit_on_entry (d : Control T P k Q f B F X G t)
    (cl : ClosedPayoff T P) (v : Body T (kept T P k Q f X t) p)
    (e : depth T f ≤ n) (u : M.mem (cut p n) X) :
    ¬M.mem p P ∧ ∃ m : N M, n ≤ m ∧ M.mem (cut p m) (missing T P) ∧
      M.mem (cut p m) (goals (d.tree.res d.at_stem).tree (missing T P)) := by
  rw [d.length] at e
  obtain ⟨i,_,h⟩ := d.hit v e u
  have o := (complement_code cl v.1).mpr ⟨i,h⟩
  obtain ⟨m,l,b⟩ := long_miss cl v.1 o n
  have j := (missing_iff T P _).mpr ⟨v.1.2 m,b⟩
  exact ⟨o,m,l,j,(goals_iff _ _ _).mpr ⟨d.pruning.sub _ (v.2 m),j⟩⟩

end IU8111DC.TreeGame.Challenge.Fixed
