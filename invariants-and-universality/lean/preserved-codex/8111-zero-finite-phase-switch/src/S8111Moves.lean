import S8111Read

/-! One-step laws on any compatible edge, including arbitrary legal False moves. -/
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


def Matches (T : Tree M) (J h x : M.obj) :=
  OptionAt T h x ∧ (Turn True (depth T h) → x = read M J h)

theorem Policy.from_safe (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (u : Safe T k Q X h) (e : Matches T J h x) :
    let y := yesWord T k Q X w h
    let R := Positive.defense T k Q (cut h (finish k)) X
    let b := snoc h (depth T h) x
    M.mem b Q ∧ (Safe T k Q X b ∨ M.mem b X) ∧
    (Turn True (depth T h) →
      x = raw M s y ∧ M.mem b R ∧ Safe T k Q X b ∧
      read M s y = M.ordered x (residual T R b) ∧
      yesWord T k Q X w b = snoc y (depth T h) (read M s y)) := by
  by_cases r : Turn True (depth T h)
  · have p := (e.2 r).trans (d.safe g r u)
    subst x
    obtain ⟨_,m,l,t⟩ := d.setup.safe_choice g.2.1 g.2.2.1 u r
    exact ⟨l.1,.inl l,fun _ => ⟨rfl,m,l,t⟩⟩
  have q := d.setup.opponent u.1 g.2.1 ((other_turn _).mpr r) e.1
  refine ⟨q,?_,fun v => (r v).elim⟩
  by_cases b : M.mem (snoc h (depth T h) x) X
  · exact .inr b
  exact .inl ⟨q,u.2.extend g.1 e.1.1 b⟩

theorem Policy.from_pending (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (u : Pending T P k Q X h) (e : Matches T J h x) :
    let b := snoc h (depth T h) x
    M.mem b Q ∧ Reachability.Lower M X G h b ∧
    (Turn True (depth T h) → x = read M t h) := by
  have m := fun r => (e.2 r).trans (d.pending g r u)
  by_cases r : Turn True (depth T h)
  · obtain ⟨_,v⟩ := d.setup.pending_choice u g.2.2.1 r
    dsimp only
    rw [m r]
    exact ⟨v.1,v.2,fun _ => rfl⟩
  have b := (other_turn _).mpr r
  exact ⟨d.setup.opponent u.1 g.2.1 b e.1,
    d.setup.on_reply u.1 g.2.1 b e.1 u.2.1
      (fun j => u.2.2 ((hit_iff g.1 g.2.2.1).mpr j)),m⟩

theorem Policy.from_locked (d : Policy c k s A z a Q w f B F X G t L J)
    (g : Good T P k f Q X h) (u : Locked T P k Q h) (e : Matches T J h x) :
    let y := noWord T P k w h
    let R := Negative.cert T (Negative.witness T P k h)
    let b := snoc h (depth T h) x
    Locked T P k Q b ∧ Negative.first T P k b = Negative.first T P k h ∧
    Negative.witness T P k b = Negative.witness T P k h ∧
    cut (noWord T P k w b) (depth T h) = y ∧
    (Turn True (depth T h) →
      x = raw M s y ∧ M.mem b R ∧ read M s y = M.ordered x (residual T R b) ∧
      noWord T P k w b = snoc y (depth T h) (read M s y)) := by
  have l := child g.1 e.1.1
  obtain ⟨b,i,v⟩ := u.extends_all g.1 e.1.2 l
  obtain ⟨j,_,_,_,_⟩ := d.setup.committed g.1 g.2.1 u
  refine ⟨b,i,v,?_,?_⟩
  · unfold noWord
    rw [v]
    exact j.truncate g.1 (Negative.witness_spec g.1 u.1).2.1 l e.1.2
  intro r
  rw [(e.2 r).trans (d.locked g r u)]
  exact ⟨rfl,(d.setup.locked_choice g.1 g.2.1 g.2.2.1 u r).2⟩

end IU8111DC.TreeGame.Challenge.Phase
