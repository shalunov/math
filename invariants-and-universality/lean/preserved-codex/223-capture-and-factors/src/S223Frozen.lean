import S223Collision
open IU16410 IU823FO IU821FO IU222FO IU221FO Classical
noncomputable section
namespace IU223FO.Lists
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z e B : M.obj} {n m w b : N M}

theorem resplice (v : M.sub F I) (r t w : M.obj) :
    splice M I F (splice M I F r t) w = splice M I F r w := by
  apply rows_eq (spliced _ _ _ _ _) (spliced _ _ _ _ _)
  intro i hi
  rw [splice_at hi,splice_at hi]
  split
  next h => rw [splice_at (v _ h),ite_eq_left h]
  next => rfl

theorem fixed_miss (ad : AD M) (c : CountableIn M I) (l : RealList M I B)
    (h : Head M I F) (r z : M.obj) :
    Typical M (diff M I F) (fun t => ¬Miss M I B (splice M I F r t) z) := by
  let P := fun t => M.mem z (read M B (splice M I F r t))
  have inv (t w) (_ : Rows M (diff M I F) t) (_ : Rows M (diff M I F) w)
      (p : FlipPair M (diff M I F) t w) : P t ↔ P w := by
    unfold P
    rw [l.2 _ _ (spliced _ _ _ _ _) (spliced _ _ _ _ _) (splice_flip p r)]
  rcases zero_one_of_ad M ad (tail_count c F) P (by unfold P; fl222) inv with yes | no
  · apply typical_all
    intro t _ bad
    apply bad.2
    refine ⟨F,h,?_⟩
    exact yes.imp (fun w _ m => by rwa [resplice h.1])
  exact no.subset (fun _ _ n => (byContradiction n).1)

def Collision (M : Model.{u}) (I F B t r : M.obj) :=
  ∃ z, Miss M I B r z ∧ M.mem z (read M B (splice M I F r t))

theorem collisionD (I F B t : M.obj) {r : Γ → M.obj} (u : V A r) :
    D A (fun x => Collision M I F B t (r x)) := by
  apply D.ex
  exact (missD I B u.up (V.last _)).and ((V.last _).mem
    ((V.const B).rd (d_splice (V.const _) (V.const _) u.up (V.const t))))

/-- A genuine collision with a fixed complementary draw uses a captured
label almost surely. The intersection ranges over one internal list. -/
theorem no_collision (ad : AD M) (c : CountableIn M I) (l : RealList M I B)
    (h : Head M I F) (t : M.obj) : Null M I (Collision M I F B t) := by
  have p : Typical M I (fun r => ¬Collision M I F B t r) := by
    apply (section_iff (sections_of_ad M ad) c h.1 (diff_spec _ _ _)
      (P:=fun r => ¬Collision M I F B t r) (collisionD I F B t (V.root _)).neg).mpr
    apply typical_all
    intro r _
    obtain ⟨g,seq,lists⟩ := l.1 _ (spliced M I F r t)
    have u := simultaneous_of_ad ad (tail_count c F) (countable_omega M)
      (fun z w => ¬Miss M I B (splice M I F r w) (read M g z))
      (by apply D.neg; apply missD <;> fl222)
      (fun z _ => fixed_miss ad c l h r (read M g z))
    apply u.imp
    rintro w _ a ⟨z,e,b⟩
    rw [resplice h.1] at b
    obtain ⟨j,hj⟩ := (lists z).mp b
    have v := a _ j.ok
    obtain ⟨_,_,y⟩ := seq.1 _ hj
    obtain ⟨_,w'⟩ := op_inj (M:=M) y
    rw [w'] at hj e
    rw [seq_read seq j hj] at v
    exact v e
  exact Null.subset p (fun _ _ e v => v e)

end IU223FO.Lists
