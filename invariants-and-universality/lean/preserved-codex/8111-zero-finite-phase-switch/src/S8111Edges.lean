import S8111Invariant

/-! Simultaneous laws for each legal edge from a trace. Only True moves are restricted by the coded policy. -/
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


structure Transition (T : Tree M) (P : M.obj) (k : N M) (s Q w f X G t J h x : M.obj) : Prop where
  compatible : Matches T J h x
  good : Good T P k f Q X h
  next : Good T P k f Q X (snoc h (depth T h) x)
  safe : Safe T k Q X h →
    let y := yesWord T k Q X w h
    let R := Positive.defense T k Q (cut h (finish k)) X
    let b := snoc h (depth T h) x
    M.mem b Q ∧ (Safe T k Q X b ∨ M.mem b X) ∧
    (Turn True (depth T h) →
      x = raw M s y ∧ M.mem b R ∧ Safe T k Q X b ∧
      read M s y = M.ordered x (residual T R b) ∧
      yesWord T k Q X w b = snoc y (depth T h) (read M s y))
  pending : Pending T P k Q X h →
    let b := snoc h (depth T h) x
    M.mem b Q ∧ (Turn True (depth T h) → x = read M t h) ∧
    Reachability.Lower M X G h b ∧
    (Pending T P k Q X b ∨ (Locked T P k Q b ∧ Negative.first T P k b = S (depth T h) ∧
      Negative.witness T P k b = b))
  commit : ¬Negative.Available T P k h →
    let b := snoc h (depth T h) x
    M.mem b (missing T P) → Locked T P k Q b ∧ Negative.first T P k b = S (depth T h) ∧
      Negative.witness T P k b = b ∧ M.mem b X
  locked : Locked T P k Q h →
    let y := noWord T P k w h
    let R := Negative.cert T (Negative.witness T P k h)
    let b := snoc h (depth T h) x
    Locked T P k Q b ∧ Negative.first T P k b = Negative.first T P k h ∧
    Negative.witness T P k b = Negative.witness T P k h ∧
    cut (noWord T P k w b) (depth T h) = y ∧
    (Turn True (depth T h) →
      x = raw M s y ∧ M.mem b R ∧ read M s y = M.ordered x (residual T R b) ∧
      noWord T P k w b = snoc y (depth T h) (read M s y))

theorem Policy.transition (d : Policy c k s A z a Q w f B F X G t L J)
    (u : Good T P k f Q X h) (e : Matches T J h x) :
    Transition T P k s Q w f X G t J h x := by
  refine ⟨e,u,d.next_good u e,fun v => d.from_safe u v e,?_,?_,fun v => d.from_locked u v e⟩
  · intro v
    have a := d.from_pending u v e
    exact ⟨a.1,a.2.2,d.pending_step u e v⟩
  intro v
  dsimp only
  intro b
  have a := d.switch u e v
  exact ⟨a.2.1.mpr b,a.2.2.1 b⟩

theorem Policy.edges (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h)
    (l : finish k ≤ depth T h) (x : M.obj) :
    Trace T f J (snoc h (depth T h) x) ↔
      Transition T P k s Q w f X G t J h x :=
  (u.child_iff _).trans ⟨d.transition (d.current u l),fun v => v.compatible⟩

theorem Policy.false_edge (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h)
    (l : finish k ≤ depth T h) (r : Turn False (depth T h)) (e : OptionAt T h x) :
    Trace T f J (snoc h (depth T h) x) ∧ Transition T P k s Q w f X G t J h x :=
  let m : Matches T J h x := ⟨e,fun q => ((other_turn _).mp r q).elim⟩
  ⟨(u.child_iff _).mpr m,d.transition (d.current u l) m⟩

theorem Policy.true_edge (d : Policy c k s A z a Q w f B F X G t L J) (u : Trace T f J h)
    (l : finish k ≤ depth T h) (r : Turn True (depth T h)) :
    Trace T f J (snoc h (depth T h) (read M J h)) ∧
    Transition T P k s Q w f X G t J h (read M J h) := by
  have b := (turns_iff _ _ M.omega _).mpr ⟨u.1,r,(depth T h).ok⟩
  have m : Matches T J h (read M J h) := ⟨⟨d.legal.1.2 _ b,d.legal.2 _ b⟩,fun _ => rfl⟩
  exact ⟨(u.child_iff _).mpr m,d.transition (d.current u l) m⟩

end IU8111DC.TreeGame.Challenge.Phase
