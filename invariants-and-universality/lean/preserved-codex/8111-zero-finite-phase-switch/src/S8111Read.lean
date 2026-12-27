import S8111Graph

/-! Readback of the actual graph at the forced prefix, off the fixed branch and in each phase. -/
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


theorem Policy.at_node (d : Policy c k s A z a Q w f B F X G t L J)
    (v : M.mem h T.nodes) (r : Turn True (depth T h)) :
    read M J h = chooseAt T P k s Q w f X t L h :=
  d.exact.get ((turns_iff _ _ _ _).mpr ⟨v,r,(depth T h).ok⟩)

theorem Policy.before (d : Policy c k s A z a Q w f B F X G t L J) (e : Early T f h) (r : Turn True (depth T h)) :
    read M J h = read M f (depth T h).v := by
  have a := T.closed _ (d.setup.region.tree.sub _ d.setup.stem) _ e.1.1
  rw [e.1.2] at a
  have b : ¬Good T P k f Q X h := fun j => nlt j.2.1.1 e.2
  rw [d.at_node a r,chooseAt,ite_eq_right b,ite_eq_left e]

theorem Policy.stem (d : Policy c k s A z a Q w f B F X G t L J) :
    M.mem f T.nodes ∧ Obeys (M:=M) True J f (depth T f).v ∧
    read M J (cut f (ask k)) = a := by
  have v := d.setup.region.tree.sub _ d.setup.stem
  have obey : Obeys (M:=M) True J f (depth T f).v := by
    intro i e r
    have j := le_of_lt (show i < depth T f from e)
    have u := dcut v j
    rw [d.before ⟨initial v j,by rw [u]; exact e⟩ (by rwa [u]),u]
  have m := (d.setup.matching v (same v)).2.1
  have l : ask k < depth T f := by rw [d.setup.offer.readback.stem_length]; exact earlier _
  exact ⟨v,obey,(obey _ l (ask_turn k)).symm.trans m⟩

theorem Policy.default_move (d : Policy c k s A z a Q w f B F X G t L J)
    (v : M.mem h T.nodes) (r : Turn True (depth T h))
    (u : ¬Good T P k f Q X h) (e : ¬Early T f h) :
    LeastOption T L h (read M J h) := by
  obtain ⟨_,o,p,i⟩ := d.order
  rw [d.at_node v r,chooseAt,ite_eq_right u,ite_eq_right e]
  exact select_spec o p i v

theorem Policy.safe (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (r : Turn True (depth T h)) (u : Safe T k Q X h) :
    read M J h = raw M s (yesWord T k Q X w h) := by
  rw [d.at_node g.1 r,chooseAt,ite_eq_left g,ite_eq_right (u.no_hit d.setup.region g.2.2.1),
    ite_eq_left u.2]

theorem Policy.pending (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (r : Turn True (depth T h)) (u : Pending T P k Q X h) :
    read M J h = read M t h := by
  rw [d.at_node g.1 r,chooseAt,ite_eq_left g,ite_eq_right u.2.2,
    ite_eq_right (u.entered d.setup.region.tree g.2.2.1)]

theorem Policy.locked (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (r : Turn True (depth T h)) (u : Locked T P k Q h) :
    read M J h = raw M s (noWord T P k w h) := by
  rw [d.at_node g.1 r,chooseAt,ite_eq_left g,ite_eq_left u.1]

end IU8111DC.TreeGame.Challenge.Phase
