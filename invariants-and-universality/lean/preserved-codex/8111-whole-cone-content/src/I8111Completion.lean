import I8111Extend

/-! Internal induction over all later cuts. An actual False lift follows from local preservation and equality of the projected moves. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


theorem Frame.all_places (b : Frame T P k E y p)
    (step : ∀ n : N M, finish k ≤ n → Place T P k y p n →
      M.mem (cut p (S n)) (carried T y (finish k))) (n : N M) :
    finish k ≤ n → Place T P k y p n := by
  apply D.ind (r:=fun j => finish k ≤ j → Place T P k y p j) _ _ _ n
  · let j := Num.norm (V.root M)
    exact ((Num.const _).le j).imp (runD T P k j (cutD (V.const _) j))
  · intro a
    rw [← anti a (zle _)]
    exact b.start
  intro i ih a
  rcases a with a|a
  · rw [← a]; exact b.start
  have l := ltS.mp a
  exact b.extend l (ih l) (step i l (ih l))

theorem Frame.complete (v : Strategy (arena c k) False s)
    (b : Frame T P k (trim (arena c k) False s (finish k)) y p)
    (early : Obeys (M:=M) False s (read M (inverseGraph T k) (cut p (ask k))) (ask k).v)
    (step : ∀ n : N M, finish k ≤ n → Place T P k y p n →
      M.mem (cut p (S n)) (carried T y (finish k)) ∧
      (Turn False n → read M p n.v = raw M s (cut (weave T k y p) n))) :
    Zero.Lifts c k False s p (weave T k y p) := by
  have all := b.all_places (fun i l d => (step i l d).1)
  have path : Path (arena c k) (weave T k y p) := by
    refine ⟨b.maps,fun i => ?_⟩
    rcases split_lt i (finish k) with l|l
    · rw [← b.maps.cut_cut (down _) (le_of_lt l),b.short]
      exact (b.replyAt.1.shorten (le_of_lt l)).node
    exact Run.node (all _ l)
  have proj : project M (projectionGraph T P k) (weave T k y p) = p := by
    apply ((projection c k).play_map path).ext b.path.1
    intro x h
    let i : N M := ⟨x,h⟩
    have t := (projection c k).at_cut path (S i)
    rw [project_read (path_run c path _),b.view] at t
    rw [← cut_get _ (next i),t,cut_get _ (next i)]
  refine Zero.lift_of_project path ?_ proj
  intro i _ r
  rcases split_lt i (finish k) with l|l
  · rcases ltS.mp (show i < S (reply k) from l) with e|e
    · subst i
      have run := b.replyAt.1.shorten (le_of_lt (later k))
      have t : M.mem (cut y (reply k)) (turns (arena c k) False (finish k).v) := by
        rw [turns_iff,show depth (arena c k) _ = reply k from run.1.length]
        exact ⟨run.node,r,l⟩
      rw [← cut_get _ l,← b.maps.cut_cut (down _) (le_of_lt l),b.short,b.replyAt.2,trim_get _ t]
    have j : i < ask k := (ltS.mp (show i < S (ask k) from e)).resolve_left (fun d => by
      rw [d,ask,turn_even] at r
      exact r)
    have node := path.2 (ask k)
    have u := (slice_iff _ (ask k) _).mpr ⟨node,by rw [path.depth_eq]; exact refl _⟩
    have t := (fixing c k).right _ u
    rw [← (projection c k).at_cut path,proj] at t
    rw [t] at early
    rw [← cut_get _ j,← b.maps.cut_cut (down _) (le_of_lt j)]
    exact early i j r
  have w := all _ l
  have e := (step i l w).2 r
  have z := (b.own v l w r).2.2
  rw [b.letter l,z,← e,b.path.edge]

end IU8111DC.TreeGame.Challenge.One
