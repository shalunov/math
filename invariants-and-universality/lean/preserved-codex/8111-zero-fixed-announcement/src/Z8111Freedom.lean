import Z8111Descent

/-! No pruning of available moves before entry, after a hit, or at any opposing turn. Between entry and hit the reacher has exactly one legal move. -/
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


theorem Control.free (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (u : M.mem x T.alphabet)
    (e : ¬Seen T k X g ∨ Seen T k (missing T P) g ∨ Turn True (depth T g)) :
    M.mem (snoc g (depth T g) x) (kept T P k Q f X t) ↔
      M.mem (snoc g (depth T g) x) (residual T Q f) := by
  rw [step d.tree v u]
  exact and_iff_left (fun a r => (e.elim (fun h => h a.1)
    (fun y => y.elim a.2 ((TreeGame.other_turn _).mp r))).elim)

theorem Control.any_before (d : Control T P k Q f B F X G t)
    (v : M.mem g (residual T Q f)) (e : ¬Seen T k X g) (u : M.mem x T.alphabet)
    (b : M.mem (snoc g (depth T g) x) (residual T Q f)) :
    M.mem (snoc g (depth T g) x) (kept T P k Q f X t) := by
  have h := untriggered ((d.tree.res d.at_stem).sub _ v) e P t
  have m := (kept_iff _ _ _ _ _ _ _ _).mpr ⟨v,h⟩
  exact (d.free m u (.inl e)).mpr b

theorem Control.local_all (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (l : depth T g = plus (depth T f) n)
    (e : Turn False n) (u : M.mem x T.alphabet) :
    M.mem (snoc g (depth T g) x) (kept T P k Q f X t) ↔
      M.mem (snoc g (depth T g) x) Q := by
  have j : Turn True (depth T g) := by rw [l]; exact (d.parity n).2.mpr e
  have r : reply k ≤ depth T g := by rw [l,← d.length]; exact leP _ _
  rw [d.free v u (.inr (.inr j))]
  exact residual_move d.tree (d.pruning.sub _ v) (d.after_stem v r) u

theorem Control.forced (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (a : Active T P k X g)
    (w : Turn False (depth T g)) :
    M.mem (read M t g) T.alphabet ∧
    M.mem (snoc g (depth T g) (read M t g)) (kept T P k Q f X t) ∧
    Lower M X G g (snoc g (depth T g) (read M t g)) ∧
    ∀ x, M.mem x T.alphabet →
      (M.mem (snoc g (depth T g) x) (kept T P k Q f X t) ↔ x = read M t g) := by
  obtain ⟨y,u,h⟩ := d.original.nextMove _ v
  have eq := ((step d.tree v u).mp h).2 a w
  subst y
  refine ⟨u,h,d.drop v a u h,fun x r => ⟨fun z => ((step d.tree v r).mp z).2 a w,?_⟩⟩
  intro p
  rwa [p]

theorem Control.earlier (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (l : depth T g < reply k) :
    cut f (depth T g) = g ∧ ¬Seen T k X g ∧ ¬Seen T k (missing T P) g :=
  ⟨(d.prefix (by rw [d.length]; exact le_of_lt l)).mp v,before l _,before l _⟩

end IU8111DC.TreeGame.Challenge.Fixed
