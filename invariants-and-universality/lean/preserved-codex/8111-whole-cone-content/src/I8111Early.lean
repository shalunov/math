import I8111Policy

/-! Exact successor readback at every fixed level, for either mover. -/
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


theorem short_step {r : Prop} (v : Strategy (arena c k) r s)
    (x : M.mem h T.nodes) (o : Turn r (depth T h)) (b : depth T h ≤ ask k) :
    let u := read M (inverseGraph T k) h
    let a := raw M s u
    OptionAt T h a ∧ (depth T h < ask k →
      read M (inverseGraph T k) (snoc h (depth T h) a) = snoc u (depth T h) (read M s u)) := by
  let u := read M (inverseGraph T k) h
  have j := fixing c k
  have m := (slice_iff T (ask k) h).mpr ⟨x,b⟩
  have y : M.mem u (arena c k).nodes := ((slice_iff _ _ _).mp (j.backward.2 _ m)).1
  have len : depth (arena c k) u = depth T h := j.length _ m
  have d : M.mem u (turns (arena c k) r M.omega) := by
    rw [turns_iff,len]
    exact ⟨y,o,(depth T h).ok⟩
  have run := (arena_iff c k _).mp y
  rw [len] at run
  have base : plain u (depth T h) = h := (project_read run).symm.trans (j.left _ m)
  have node := v.2 _ d
  have ln := next_length y (v.1.2 _ d)
  rw [len] at node ln
  have step := (arena_iff c k _).mp node
  rw [ln] at step
  obtain ⟨a,Q,g,q,e⟩ := (letter T _).mp (v.1.2 _ d)
  have eq : read M (projectionGraph T P k) (snoc u (depth T h) (read M s u)) =
      snoc h (depth T h) (raw M s u) := by
    rw [project_read step,Phase.raw,e,fst_pair,plain_snoc run.1 g q,base]
  refine ⟨⟨?_,eq ▸ j.forward.maps.2 _ node⟩,fun l => ?_⟩
  · change M.mem (firstObj M (read M s u)) T.alphabet
    rw [e,fst_pair]
    exact g
  change read M (inverseGraph T k) (snoc h (depth T h) (raw M s u)) = _
  rw [← eq]
  exact j.right _ ((slice_iff _ _ _).mpr ⟨node,by rw [ln]; exact Sle.mpr l⟩)

theorem action_legal (ac : Brief824.Relative.choice M.toSets) (o : Ordered T L)
    (v : Strategy (arena c k) True s) (m : M.mem h (turns T True M.omega)) :
    OptionAt T h (action T P k L s h) := by
  obtain ⟨u,r,_⟩ := (turns_iff _ _ _ _).mp m
  by_cases b : depth T h ≤ ask k
  · rw [action,ite_eq_left b]
    exact (short_step v u r b).1
  have l : ask k < depth T h := by
    rcases split_lt (ask k) (depth T h) with e | e
    · exact e
    exact (b e).elim
  obtain ⟨z,a,Q,w,f,j⟩ := Fixed.read_prefix (closed_challenge T P k c ac) v u (Sle.mpr l)
  obtain ⟨B,F,J,t⟩ := uniform_policy o v j
  rw [late j l rfl rfl,localRule,← t.at_node u r]
  exact ⟨t.legal.1.2 _ m,t.legal.2 _ m⟩

end IU8111DC.TreeGame.Challenge.Zero
