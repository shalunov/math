import I8111Early

/-! The first move consults only the fixed inverse. Both later lookups use legal histories of exactly the input depth or less. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem action_trim (ac : Brief824.Relative.choice M.toSets) (o : Ordered T L)
    (v : Strategy (arena c k) True s) (m : M.mem h (turns T True n.v)) :
    action T P k L (trim (arena c k) True s n) h = action T P k L s h := by
  obtain ⟨u,r,l⟩ := (turns_iff _ _ _ _).mp m
  change depth T h < n at l
  have lookup (y) (d : M.mem y (arena c k).nodes) (e : depth (arena c k) y = depth T h) :
      raw M (trim (arena c k) True s n) y = raw M s y := by
    have t : M.mem y (turns (arena c k) True n.v) := by
      rw [turns_iff,e]
      exact ⟨d,r,l⟩
    unfold Phase.raw
    rw [trim_get _ t]
  rcases split_lt (ask k) (depth T h) with b|b
  · obtain ⟨z,a,Q,w,f,j⟩ := Fixed.read_prefix (closed_challenge T P k c ac) v u (Sle.mpr b)
    have y := (turns_iff _ _ _ _).mp j.readback.domain
    have m' : M.mem z (turns (arena c k) True n.v) :=
      (turns_iff _ _ _ _).mpr ⟨y.1,y.2.1,by rw [j.readback.length]; exact trans b l⟩
    rw [late j b rfl (trim_get s m'),late j b rfl rfl]
    obtain ⟨B,F,d⟩ := uniform_setup o v j
    unfold localRule chooseAt
    split
    next g =>
      obtain ⟨safe,_,neg⟩ := g.exact d.region
      split
      next a =>
        have e := (d.no u g.2.1 (neg.mpr a)).2.2.2
        exact lookup _ e.legal e.length
      next a =>
        split
        next q =>
          have e := (d.yes g.2.1 g.2.2.1 (safe.mpr ⟨a,q⟩)).2.2.2
          exact lookup _ e.legal e.length
        rfl
    rfl
  have d := (slice_iff T (ask k) h).mpr ⟨u,b⟩
  have e := fixing c k
  unfold action
  rw [ite_eq_left b,ite_eq_left b]
  exact lookup _ ((slice_iff _ _ _).mp (e.backward.2 _ d)).1 (e.length _ d)

end IU8111DC.TreeGame.Challenge.Zero
