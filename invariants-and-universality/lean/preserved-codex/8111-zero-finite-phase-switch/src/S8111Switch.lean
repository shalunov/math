import S8111Moves

/-! At a new hit the child itself is the first witness. A pending child cannot return to the safe phase. -/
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


theorem Policy.next_good (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (e : Matches T J h x) :
    Good T P k f Q X (snoc h (depth T h) x) := by
  have j := child g.1 e.1.1
  refine ⟨e.1.2,g.2.1.transitive j e.1.2,ll g.2.2.1 j.1,?_⟩
  rcases g.2.2.2 with a|a|a
  · obtain ⟨v,r,_⟩ := d.from_safe g a e
    exact classify d.setup.region.tree v (r.imp_left And.right)
  · obtain ⟨v,r,_⟩ := d.from_pending g a e
    exact classify d.setup.region.tree v (.inr r.1)
  exact .inr (.inr (d.from_locked g a e).1)

theorem Policy.switch (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (e : Matches T J h x) (n : ¬Negative.Available T P k h) :
    let b := snoc h (depth T h) x
    M.mem b Q ∧ (Locked T P k Q b ↔ M.mem b (missing T P)) ∧
    (M.mem b (missing T P) → Negative.first T P k b = S (depth T h) ∧
      Negative.witness T P k b = b ∧ M.mem b X) ∧
    (¬M.mem b (missing T P) → (M.mem b X ↔ Pending T P k Q X b) ∧
      (¬M.mem b X ↔ Safe T k Q X b)) := by
  have r := d.next_good g e
  have j := d.setup.region
  have iff' := hit_iff (P:=P) r.1 r.2.2.1
  have v : M.mem (snoc h (depth T h) x) Q := by
    rcases g.2.2.2 with t|t|t
    · exact (d.from_safe g t e).1
    · exact (d.from_pending g t e).1
    exact (n t.1).elim
  refine ⟨v,(r.exact j).2.2.trans iff',fun a => ?_,fun a => ?_⟩
  · have y := first_new g.1 e.1 g.2.2.1 n a
    exact ⟨y.2.1,y.2.2,j.hit v a⟩
  have b := mt iff'.mp a
  refine ⟨⟨fun p => ⟨v,p,b⟩,fun p => p.2.1⟩,⟨fun p => ?_,fun p => p.out j.tree r.2.2.1⟩⟩
  exact r.2.2.2.resolve_right (fun t => t.elim (fun y => p y.2.1) (fun y => b y.1))

theorem Policy.pending_step (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (e : Matches T J h x) (u : Pending T P k Q X h) :
    let b := snoc h (depth T h) x
    Reachability.Lower M X G h b ∧
    (Pending T P k Q X b ∨ (Locked T P k Q b ∧ Negative.first T P k b = S (depth T h) ∧
      Negative.witness T P k b = b)) := by
  have j := (d.from_pending g u e).2.1
  have b := d.switch g e u.2.2
  refine ⟨j,?_⟩
  by_cases a : M.mem (snoc h (depth T h) x) (missing T P)
  · have r := b.2.2.1 a
    exact .inr ⟨b.2.1.mpr a,r.1,r.2.1⟩
  exact .inl ((b.2.2.2 a).1.mp j.1)

theorem Setup.safe_prefix (d : Setup c k s A z a Q w f B F X G t)
    (j : Below T f g) (l : finish k ≤ depth T g) (v : Below T g h) (u : Safe T k Q X h) :
    Safe T k Q X g ∧ cut (yesWord T k Q X w h) (depth T g) = yesWord T k Q X w g := by
  have a := d.region.tree.sub _ u.1
  have r := d.region.tree.closed _ u.1 _ v.1
  have b := u.2.initial a v.1
  rw [v.2] at r b
  obtain ⟨y,_,_,z'⟩ := d.yes j l ⟨r,b⟩
  obtain ⟨_,_,_,z''⟩ := d.yes (j.transitive v a) (ll l v.1) u
  rw [Negative.prefix_cut a v l] at z''
  exact ⟨⟨r,b⟩,z'.truncate z'' v⟩

end IU8111DC.TreeGame.Challenge.Phase
