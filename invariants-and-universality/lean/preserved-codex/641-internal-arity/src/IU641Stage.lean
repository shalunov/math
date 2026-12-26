import IU641Letters
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def rowStep (M : Model.{u}) (W : M.obj) (n w i j : N M) :=
  if j < n ∧ val M W j = i then M.singleton (look (cp n w) j).v else M.empty

def start (M : Model.{u}) (W : M.obj) (n w i : N M) :=
  pick M.empty (IsSeq (rowStep M W n w i))

def finalRow (M : Model.{u}) (W K : M.obj) (i j : N M) :=
  if val M W j = i then M.singleton (val M K j).v else M.empty

def finalArray (M : Model.{u}) (W K : M.obj) (i : N M) :=
  pick M.empty (IsSeq (finalRow M W K i))

theorem rowStepV (W : M.obj) {n w i j : Γ → N M}
    (hn : Num A n) (hw : Num A w) (hi : Num A i) (hj : Num A j) :
    V A (fun a => rowStep M W (n a) (w a) (i a) (j a)) := by
  unfold rowStep Sets.singleton
  apply V.ite <;> repeat' first | with_reducible apply Num.look | fo2

theorem startV (W : M.obj) {n w i : Γ → N M}
    (hn : Num A n) (hw : Num A w) (hi : Num A i) :
    V A (fun a => start M W (n a) (w a) (i a)) := by
  unfold start
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply rowStepV | fo1

theorem finalRowV (W K : M.obj) {i j : Γ → N M} (hi : Num A i) (hj : Num A j) :
    V A (fun a => finalRow M W K (i a) (j a)) := by
  unfold finalRow Sets.singleton
  apply V.ite <;> fo

theorem finalV (W K : M.obj) {i : Γ → N M} (hi : Num A i) :
    V A (fun a => finalArray M W K (i a)) := by
  unfold finalArray
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply finalRowV | fo1

theorem startSeq (M : Model.{u}) (W : M.obj) (n w i : N M) :
    IsSeq (rowStep M W n w i) (start M W n w i) := by
  apply pick_set
  apply seq_exists
  apply rowStepV <;> fo

theorem finalSeq (M : Model.{u}) (W K : M.obj) (i : N M) :
    IsSeq (finalRow M W K i) (finalArray M W K i) := by
  apply pick_set
  apply seq_exists
  apply finalRowV <;> fo

theorem single_mem (n : N M) : M.mem (M.singleton n.v) (cantor M) := by
  apply (M.power_spec _ _).mpr
  intro x hx
  rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> exact n.ok

theorem startGrid (M : Model.{u}) (W : M.obj) (n w i : N M) :
    M.mem (start M W n w i) (grid M) := by
  have e := startSeq M W n w i
  apply (space_spec _ _ _).mpr
  refine ⟨fun z => (e z).trans (by simp only [seq_read e]),?_⟩
  intro j
  rw [seq_read e,rowStep]
  split
  · exact single_mem _
  · exact empty_real M

theorem finalGrid (M : Model.{u}) (W K : M.obj) (i : N M) :
    M.mem (finalArray M W K i) (grid M) := by
  have e := finalSeq M W K i
  apply (space_spec _ _ _).mpr
  refine ⟨fun z => (e z).trans (by simp only [seq_read e]),?_⟩
  intro j
  rw [seq_read e,finalRow]
  split
  · exact single_mem _
  · exact empty_real M

theorem grid_ext {x y : M.obj} (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (h : ∀ j : N M, read M x j.v = read M y j.v) : x = y := by
  apply M.ext
  intro z
  rw [((space_spec _ _ _).mp hx).1 z,((space_spec _ _ _).mp hy).1 z]
  exact exists_congr fun j => by simp only [h j]

theorem read_step (M : Model.{u}) (W : M.obj) (n w i j m : N M) :
    read M (start M W (S n) (cp m w) i) j.v =
      if j = n ∧ val M W n = i then M.singleton m.v else read M (start M W n w i) j.v := by
  rw [seq_read (startSeq _ _ _ _ _),seq_read (startSeq _ _ _ _ _)]
  unfold rowStep
  by_cases e : j = n
  · subst j
    have k : look (cp (S n) (cp m w)) n = m := by
      rw [look,lo_cp,hi_cp,pred_s,(cut_le _ _).mpr (refl _),pop,
        iter_zero _ (s:=fun _ x => hi x) (fun _ h => h.hi),lo_cp]
    simp only [next,ir,k,true_and,false_and,ite_false]
  · have l : j < S n ↔ j < n := ltS.trans (or_iff_right e)
    simp only [l,e,false_and,ite_false]
    split
    next h =>
      have k : look (cp (S n) (cp m w)) j = look (cp n w) j := by
        unfold look
        rw [lo_cp,lo_cp,hi_cp,hi_cp,pred_s,cutstep h.1,pop_shift,hi_cp]
      rw [k]
    next => rfl

theorem unaltered (M : Model.{u}) (W : M.obj) {n w i m : N M} (e : val M W n ≠ i) :
    start M W (S n) (cp m w) i = start M W n w i := by
  apply grid_ext (startGrid _ _ _ _ _) (startGrid _ _ _ _ _)
  intro j
  rw [read_step,ite_eq_right (fun h => e h.2)]

theorem zero_after (M : Model.{u}) (W : M.obj) (n w i j : N M) (h : n ≤ j) :
    read M (start M W n w i) j.v = M.empty := by
  rw [seq_read (startSeq _ _ _ _ _),rowStep,ite_eq_right (fun t => nlt h t.1)]

theorem singleton_ne_empty (n : N M) : M.singleton n.v ≠ M.empty := by
  intro e
  exact M.empty_spec _ (e ▸ (show M.mem n.v (M.singleton n.v) from (M.pair_spec n.v n.v _).mpr (.inl rfl)))

theorem start_diff (M : Model.{u}) (W : M.obj) (n w m : N M) :
    read M (start M W (S n) (cp m w) (val M W n)) n.v ≠
      read M (start M W n w (val M W n)) n.v := by
  rw [read_step,ite_eq_left ⟨rfl,rfl⟩,zero_after _ _ _ _ _ _ (refl _)]
  exact singleton_ne_empty _

end IU641.FO
