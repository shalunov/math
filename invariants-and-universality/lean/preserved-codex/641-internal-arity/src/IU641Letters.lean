import IU641X1Map
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


theorem cases3 {i : N M} (h : i < threeN M) : i = 0 ∨ i = S 0 ∨ i = S (S 0) := by
  rcases ltS.mp h with e|h'
  · exact .inr (.inr e)
  rcases ltS.mp h' with e|h''
  · exact .inr (.inl e)
  exact .inl ((ltS.mp h'').elim id (fun g => (lt0 _ g).elim))

theorem small3 (M : Model.{u}) :
    (0 : N M) < threeN M ∧ S 0 < threeN M ∧ S (S 0) < threeN M :=
  ⟨ltS.mpr (zle _),trans (next _) (next _),next _⟩

def third (a b : N M) : N M :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else
  if a ≠ S 0 ∧ b ≠ S 0 then S 0 else S (S 0)

theorem third_spec (a b : N M) :
    third a b < threeN M ∧ third a b ≠ a ∧ third a b ≠ b := by
  obtain ⟨z,o,t⟩ := small3 M
  unfold third
  split
  next e => exact ⟨z,e.1.symm,e.2.symm⟩
  next h =>
    split
    next e => exact ⟨o,e.1.symm,e.2.symm⟩
    next g =>
      have nz : S (S (0 : N M)) ≠ 0 := sn _
      have no : S (S (0 : N M)) ≠ S 0 := (ne_of_lt (next _)).symm
      refine ⟨t,?_,?_⟩
      · rintro rfl
        have p : b = 0 := Classical.byContradiction fun k => h ⟨nz,k⟩
        exact g ⟨no,by rw [p]; exact (sn _).symm⟩
      · rintro rfl
        have p : a = 0 := Classical.byContradiction fun k => h ⟨k,nz⟩
        exact g ⟨by rw [p]; exact (sn _).symm,no⟩

def tick (M : Model.{u}) (x : M.obj) (n w : N M) :=
  cp (hi w) (if pulse M x n then third (lo w) (hi w) else lo w)

theorem tickStep (M : Model.{u}) (x : M.obj) : Step (tick M x) := by
  intro Γ A i j h g
  unfold tick third pulse mark
  fd

def pairState (M : Model.{u}) (x : M.obj) := iter (cp 0 (S 0)) (tick M x)
def letter (M : Model.{u}) (x : M.obj) (n : N M) := lo (pairState M x n)

theorem stateN (M : Model.{u}) (x : M.obj) {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}
    (h : Num A i) : Num A (fun a => pairState M x (i a)) := by
  apply Num.iter (s:=fun _ => tick M x) (Num.const _) h
  apply tickStep <;> fo

theorem tick_good (M : Model.{u}) (x : M.obj) (n : N M) :
    lo (pairState M x n) < threeN M ∧ hi (pairState M x n) < threeN M ∧
      lo (pairState M x n) ≠ hi (pairState M x n) := by
  apply D.ind (r:=fun i => lo (pairState M x i) < threeN M ∧
    hi (pairState M x i) < threeN M ∧ lo (pairState M x i) ≠ hi (pairState M x i)) _ _ _ n
  · repeat' first | with_reducible apply stateN | fo2
  · unfold pairState
    rw [iter_zero _ (tickStep M x),lo_cp,hi_cp]
    exact ⟨(small3 M).1,(small3 M).2.1,(sn _).symm⟩
  intro i h
  unfold pairState
  rw [iter_succ _ (tickStep M x),tick,lo_cp,hi_cp]
  split
  · exact ⟨h.2.1,(third_spec _ _).1,(third_spec _ _).2.2.symm⟩
  · exact ⟨h.2.1,h.1,h.2.2.symm⟩

def Legal (M : Model.{u}) (W : M.obj) :=
  (∀ n, val M W n < threeN M) ∧ ∀ n, val M W n ≠ val M W (S n)

theorem spell (M : Model.{u}) (x : M.obj) :
    ∃ W, Legal M W ∧ ∀ n, pulse M x n ↔ val M W n ≠ val M W (S (S n)) := by
  obtain ⟨W,e⟩ := graph_exists (t:=letter M x) ((stateN M x (Num.norm (V.root M))).lo)
  have l (n : N M) : val M W (S n) = hi (pairState M x n) := by
    rw [e.val_eq,letter,pairState,iter_succ _ (tickStep M x),tick,lo_cp]
  refine ⟨W,⟨fun n => by rw [e.val_eq]; exact (tick_good M x n).1,fun n => ?_⟩,?_⟩
  · rw [l,e.val_eq]
    exact (tick_good M x n).2.2
  · intro n
    rw [l (S n),e.val_eq,letter]
    unfold pairState
    rw [iter_succ _ (tickStep M x),tick,hi_cp]
    split
    next p => exact iff_of_true p (third_spec _ _).2.1.symm
    next p => exact iff_of_false p (fun f => f rfl)

end IU641.FO
