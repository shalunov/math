import S8111Words

/-! The selected arena move stays in the current defense or certificate, and the entire enlarged child agrees. -/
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


theorem same_child (v : Strategy (arena c k) True s) (r : Run T P k (depth T h) y)
    (e : read M (projectionGraph T P k) y = h) (l : finish k ≤ depth T h)
    (turn : Turn True (depth T h)) (n : depth T g = S (depth T h))
    (q : g = snoc h (depth T h) (raw M s y)) (r' : Run T P k (depth T g) Y)
    (e' : read M (projectionGraph T P k) Y = g)
    (j : cut y (reply k) = cut Y (reply k))
    (a' : carried T y (finish k) = carried T Y (finish k)) :
    Y = snoc y (depth T h) (read M s y) := by
  obtain ⟨_,_,_,u,b⟩ := projected v r e l turn a'
  rw [← n] at u
  rw [← q] at b
  apply Negative.fixed_unique r' u e' b
  · rw [← j]
    have i := ll (le_of_lt (later k)) l
    apply (r.1.clip (sub_of_le i)).extN
      (u.1.clip (sub_of_le (by rw [n]; exact ll i (le_of_lt (next _)))))
    intro m t
    rw [clip_get _ t,clip_get _ t,snoc_old _ _ (tll t i)]
  have d : Agrees (snoc y (depth T h) (read M s y)) y (depth T h) :=
    fun _ m => snoc_old _ _ m
  rw [agree_carried d T l,a']

theorem Setup.safe_choice (d : Setup c k s A z a Q w f B F X G t)
    (j : Below T f h) (l : finish k ≤ depth T h) (e : Safe T k Q X h)
    (turn : Turn True (depth T h)) :
    let b := cut h (finish k)
    let R := Positive.defense T k Q b X
    let y := yesWord T k Q X w h
    let x := raw M s y
    let g := snoc h (depth T h) x
    OptionAt T h x ∧ M.mem g R ∧ Safe T k Q X g ∧
    read M s y = M.ordered x (residual T R g) ∧
    yesWord T k Q X w g = snoc y (depth T h) (read M s y) := by
  obtain ⟨b,_,_,u⟩ := d.yes j l e
  obtain ⟨opt,mem,lab,_⟩ := projected d.strategy u.run u.projects l turn u.fixed
  let x := raw M s (yesWord T k Q X w h)
  let g := snoc h (depth T h) x
  have a' : Safe T k Q X g := ⟨b.ready.sub _ mem,((Positive.defense_iff _ _ _ _ _ _).mp mem).2⟩
  have k' := d.region.tree.sub _ e.1
  have c' : Below T h g := child k' opt.1
  obtain ⟨_,_,_,p⟩ := d.yes (j.transitive c' opt.2) (ll l c'.1) a'
  refine ⟨opt,mem,a',lab,same_child d.strategy u.run u.projects l turn
    (next_length k' opt.1) rfl p.run p.projects (u.short.trans p.short.symm) ?_⟩
  rw [u.fixed,p.fixed,Negative.prefix_cut opt.2 c' l]

theorem Setup.locked_choice (d : Setup c k s A z a Q w f B F X G t)
    (v : M.mem h T.nodes) (j : Below T f h) (l : finish k ≤ depth T h)
    (o : Locked T P k Q h) (turn : Turn True (depth T h)) :
    let b := Negative.witness T P k h
    let y := noWord T P k w h
    let x := raw M s y
    let g := snoc h (depth T h) x
    OptionAt T h x ∧ M.mem g (Negative.cert T b) ∧
    read M s y = M.ordered x (residual T (Negative.cert T b) g) ∧
    noWord T P k w g = snoc y (depth T h) (read M s y) := by
  obtain ⟨_,_,_,u⟩ := d.no v j o
  obtain ⟨opt,mem,lab,_⟩ := projected d.strategy u.run u.projects l turn u.fixed
  have c' := child v opt.1
  obtain ⟨r,_,b⟩ := o.extends_all v opt.2 c'
  obtain ⟨_,_,_,p⟩ := d.no opt.2 (j.transitive c' opt.2) r
  refine ⟨opt,mem,lab,same_child d.strategy u.run u.projects l turn
    (next_length v opt.1) rfl p.run p.projects (u.short.trans p.short.symm) ?_⟩
  rw [u.fixed,p.fixed,b]

end IU8111DC.TreeGame.Challenge.Phase
