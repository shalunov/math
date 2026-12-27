import S8111States

/-! Every legal reply enters a phase, with a real strict decrease from an entered unhit stem. -/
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
variable {T : Tree M} {B F G H J P Q R U W X Y A D' a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem Setup.on_reply (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h Q) (e : Below T f h) (r : Turn False (depth T h)) (u : OptionAt T h x)
    (b : M.mem h X) (no : ¬M.mem h (missing T P)) :
    Reachability.Lower M X G h (snoc h (depth T h) x) := by
  have m : ¬M.mem h (Reachability.goals d.region.tree.tree (missing T P)) :=
    fun j => no ((Reachability.goals_iff _ _ _).mp j).2
  have j := (d.region.stable.lower b m).resolve_left (fun y => (other_turn _).mp r y.1)
  exact j.2 _ ⟨u.1,d.opponent v e r u⟩

theorem Setup.first_reply (d : Setup c k s A z a Q w f B F X G t)
    (u : OptionAt T f x) :
    let h := snoc f (depth T f) x
    depth T h = finish k ∧ Turn True (depth T h) ∧ M.mem h Q ∧
    Good T P k f Q X h ∧
    (M.mem f X → ¬M.mem f (missing T P) → Reachability.Lower M X G f h) ∧
    (M.mem h (missing T P) → Locked T P k Q h ∧ Negative.first T P k h = finish k ∧
      Negative.witness T P k h = h) ∧
    (M.mem f (missing T P) → M.mem h (missing T P)) := by
  let h := snoc f (depth T f) x
  have v := d.region.tree.sub _ d.stem
  have e := child v u.1
  have q := d.opponent d.stem (same v) d.odd u
  have l : depth T h = finish k := by
    rw [show depth T h = _ from next_length v u.1,d.offer.readback.stem_length]
    rfl
  have j : finish k ≤ depth T h := by rw [l]; exact refl _
  have hit : M.mem h (missing T P) → Locked T P k Q h ∧ Negative.first T P k h = finish k ∧
      Negative.witness T P k h = h := by
    intro miss
    have a : cut h (finish k) = h := by rw [← l]; exact (finite_node (T:=T) u.2).cut_self
    obtain ⟨b,i,r⟩ := fits_finish u.2 j (refl _) (by rw [a]; exact miss)
    exact ⟨⟨b,by rw [r,a]; exact q⟩,i,r.trans a⟩
  have lower := d.on_reply d.stem (same v) d.odd u
  refine ⟨l,by change Turn True (depth T h); rw [l]; exact Positive.finish_true _,q,
    ⟨u.2,e,j,?_⟩,lower,hit,persist u.2 e⟩
  by_cases m : M.mem f (missing T P)
  · exact .inr (.inr (hit (persist u.2 e m)).1)
  apply classify d.region.tree q
  by_cases b : M.mem f X
  · exact .inr (lower b m).1
  by_cases y : M.mem h X
  · exact .inr y
  have clear : Positive.Clear T k X f := by
    intro i r t
    have o := anti (by rw [d.offer.readback.stem_length]; exact r : depth T f ≤ i) t
    rw [← o,(finite_node (T:=T) v).cut_self]
    exact b
  exact .inl (clear.extend v u.1 y)

theorem Setup.pending_choice (d : Setup c k s A z a Q w f B F X G t)
    (v : Pending T P k Q X h) (l : finish k ≤ depth T h) (e : Turn True (depth T h)) :
    OptionAt T h (read M t h) ∧ M.mem (snoc h (depth T h) (read M t h)) Q ∧
    Reachability.Lower M X G h (snoc h (depth T h) (read M t h)) := by
  have j : M.mem h (turns d.region.tree.tree True M.omega) :=
    (turns_iff _ _ _ _).mpr ⟨v.1,e,(depth T h).ok⟩
  have m : ¬M.mem h (Reachability.goals d.region.tree.tree (missing T P)) :=
    fun a => v.2.2 ((hit_iff (d.region.tree.sub _ v.1) l).mpr ((Reachability.goals_iff _ _ _).mp a).2)
  have r := d.down.at_turn j
  exact ⟨⟨r.1.1,d.region.tree.sub _ r.1.2⟩,r.1.2,r.2 v.2.1 m⟩

end IU8111DC.TreeGame.Challenge.Phase
