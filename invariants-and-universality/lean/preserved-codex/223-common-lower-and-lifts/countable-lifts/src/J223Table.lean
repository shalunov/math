import J223Code
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
namespace Plan
variable (P : Plan M)

def loc (n : N M) := pick M.empty (fun j => M.mem j P.J ∧ P.tag j = n)
def signal (t : M.obj) (n : N M) :=
  view M (read M (read M P.R (P.loc n)) (copy M P.L P.q (slot M P.e' (P.loc n)) t))

theorem local_index (hj : M.mem j P.J) : P.loc (P.tag j) = j :=
  pick_spec (p:=fun i => M.mem i P.J ∧ P.tag i = P.tag j)
    ⟨hj,rfl⟩ (fun _ h => P.tag_eq h.1 hj h.2)

theorem signalD {n : Γ → N M} {t : Γ → M.obj} (u : V A t) (h : Num A n) :
    RV A (fun x => P.signal (t x) (n x)) := by
  have l : V A (fun x => P.loc (n x)) := by
    apply V.pick (r:=fun x j => M.mem j P.J ∧ P.tag j = n x) (V.const _)
    unfold tag slot; cp223
  unfold signal
  apply RV.view
  exact ((V.const _).rd l).rd (d_copy (V.const _) (V.const _) (by unfold slot; cp223) u)

def cell (v t x : M.obj) (b : N M) :=
  if P.used x then
    (runAt (P.signal t (lo (asN M x))) (look b (hi (asN M x)))).v
  else read M v x

def table (v t : M.obj) (w : N M) :=
  array M M.omega (fun x => P.cell v t x (look w (lo (asN M x))))

theorem cellD {v t x : Γ → M.obj} {b : Γ → N M}
    (a : V A v) (u : V A t) (h : V A x) (c : Num A b) :
    V A (fun i => P.cell (v i) (t i) (x i) (b i)) := by
  unfold cell
  apply V.ite
  · unfold used suppAt pos addr tag slot; cp223
  · apply RV.v
    apply runD
    · exact P.signalD u (by fu)
    exact Num.look c (by fu)
  exact a.rd h

theorem tableD {v t : Γ → M.obj} {w : Γ → N M}
    (a : V A v) (u : V A t) (b : Num A w) :
    V A (fun i => P.table (v i) (t i) (w i)) := by
  apply V.pick (r:=fun i => ArrayOf M M.omega
    (fun x => P.cell (v i) (t i) x (look (w i) (lo (asN M x))))) (V.const _)
  unfold ArrayOf
  repeat' first | with_reducible apply P.cellD | with_reducible apply Num.look | cp223step

theorem table_at (v t : M.obj) (w : N M) (h : M.mem i M.omega) :
    read M (P.table v t w) i = P.cell v t i (look w (lo (asN M i))) :=
  array_read (array_spec (f:=fun x => P.cell v t x (look w (lo (asN M x))))
    (P.cellD (V.const _) (V.const _) (V.root _) (by fw))) h

theorem table_start (v t : M.obj) (w : N M) :
    Same M (P.mask 0) (P.table v t w) v := by
  intro i hi
  obtain ⟨a,f⟩ := (P.mask_spec _ _).mp hi
  rw [row,P.table_at v t w a,cell,ite_eq_right (fun h => lt0 _ (f h))]
  rfl

theorem table_past (v t : M.obj) (w b : N M) :
    Same M (P.mask (lo w)) (P.table v t (pushN w b)) (P.table v t w) := by
  intro i hi
  obtain ⟨a,f⟩ := (P.mask_spec _ _).mp hi
  unfold row
  rw [P.table_at _ _ _ a,P.table_at _ _ _ a]
  by_cases h : P.used i
  · rw [lookPrev _ _ (f h)]
  simp only [cell,ite_eq_right h]

theorem table_rest {T : M.obj} (hj : M.mem j P.J) (h : Band M (slot M P.e' j) T) (v t z : M.obj) (w : N M) :
    Same M (P.mask (P.tag j)) (P.table v (splice M M.omega (diff M M.omega T) t z) w)
      (P.table v t w) := by
  intro i hi
  obtain ⟨a,f⟩ := (P.mask_spec _ _).mp hi
  unfold row
  rw [P.table_at _ _ _ a,P.table_at _ _ _ a]
  by_cases b : P.used i
  · have d := f b
    obtain ⟨k,hk,y,_,rfl⟩ := b
    rw [P.address] at d
    have ne : slot M P.e' k ≠ slot M P.e' j :=
      fun e => (ne_of_lt d) (congrArg P.tag (slot_inj P.he' hk hj e))
    unfold cell signal
    rw [P.address,P.local_index hk,copy_outside h ne]
  simp only [cell,ite_eq_right b]

theorem represent (v t : M.obj) (hj : M.mem j P.J) (h : P.clean j z)
    (a : P.out j z = degree (P.signal t (P.tag j)))
    (hw : lo w = P.tag j) (old : Same M (P.mask (P.tag j)) z (P.table v t w)) :
    ∃ b, Same M (P.mask (S (P.tag j))) z (P.table v t (pushN w b)) := by
  obtain ⟨b,u⟩ := P.codes hj h _ a
  refine ⟨b,?_⟩
  intro i hi
  by_cases q : M.mem i (P.mask (P.tag j))
  · exact (old i q).trans ((P.table_past v t w b) i (by rwa [hw])).symm
  obtain ⟨k,hk,g,y,hy,rfl⟩ := P.newly hi q
  obtain rfl := P.tag_eq hk hj g
  have r : P.used (P.pos k y) := ⟨k,hk,y,hy,rfl⟩
  have a' : look (pushN w b) (P.tag k) = b := hw ▸ lookLast w b
  rw [← u _ hy,row,P.table_at _ _ _ (P.mask_sub _ _ hi),P.address,a',
    cell,ite_eq_left r,P.address,view_eq]
  simp only [pos,addr,asN_v,hi_cp]

end Plan
end IU223FO.Path
