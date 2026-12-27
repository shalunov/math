import Z8111Step

/-! One stable table and one descending strategy for the full announced residual. Neither is selected separately for later entries. -/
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


structure Control (T : Tree M) (P : M.obj) (k : N M) (Q f B F X G t : M.obj) : Prop where
  tree : Pruned T Q
  at_stem : M.mem f Q
  length : depth T f = reply k
  stable : Stable (tree.res at_stem).tree (goals (tree.res at_stem).tree (missing T P))
    False B F X G
  selected : Descending (tree.res at_stem).tree (goals (tree.res at_stem).tree (missing T P))
    False X G t

theorem first_false (l : depth T f = reply k) : firstSide (depth T f) = False := by
  apply propext
  rw [firstSide,l,reply,turn_odd]
  exact iff_of_false (fun b => b trivial) id

theorem Control.parity (d : Control T P k Q f B F X G t) (i : N M) :
    (Turn False (plus (depth T f) i) ↔ Turn True i) ∧
    (Turn True (plus (depth T f) i) ↔ Turn False i) := by
  have u := Reachability.local_turn (depth T f) i
  have v := Reachability.other_turn (depth T f) i
  rw [first_false d.length] at u v
  rw [show (¬False) = True from propext (iff_of_true id trivial)] at v
  exact ⟨u,v⟩

theorem Announcement.control (d : Announcement c k s g z a Q w f)
    (ac : Brief824.Relative.choice M.toSets) :
    ∃ B F X G t, Control T P k Q f B F X G t := by
  obtain ⟨_,_,B,F,X,G,h,_⟩ :=
    residual_open_reachability d.second.1 d.second.2.1 (missing T P) ac
  rw [first_false d.stem_length] at h
  obtain ⟨t,e⟩ := h.strategy ac
  exact ⟨B,F,X,G,t,d.second.1,d.second.2.1,d.stem_length,h,e⟩

theorem Control.pruning (d : Control T P k Q f B F X G t) :
    Pruned (d.tree.res d.at_stem).tree (kept T P k Q f X t) :=
  pruned d.tree d.at_stem d.selected.legal P k X

theorem Control.original (d : Control T P k Q f B F X G t) :
    Pruned T (kept T P k Q f X t) := unrestrict (d.tree.res d.at_stem) d.pruning

theorem Control.retains (d : Control T P k Q f B F X G t) :
    M.mem f (kept T P k Q f X t) := stem_mem d.tree d.at_stem d.pruning

theorem Control.prefix (d : Control T P k Q f B F X G t) (e : depth T g ≤ depth T f) :
    M.mem g (kept T P k Q f X t) ↔ cut f (depth T g) = g := by
  refine ⟨fun h => forced_prefix d.tree (d.pruning.sub _ h) e,fun b => ?_⟩
  exact b ▸ (stem_agreement d.tree d.at_stem d.length P X t e)

theorem Control.after_stem (d : Control T P k Q f B F X G t)
    (v : M.mem g (kept T P k Q f X t)) (l : reply k ≤ depth T g) : Below T f g := by
  have b := ((mem_res _ _ _ _).mp (d.pruning.sub _ v)).2
  rcases b with b|b
  · exact b
  exact common (Challenge.same (d.tree.sub _ d.at_stem)) b (d.tree.sub _ d.at_stem)
    (by rw [d.length]; exact l)

end IU8111DC.TreeGame.Challenge.Fixed
