import J223Room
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

def pushN (w b : N M) := cp (S (lo w)) (cp b (hi w))

theorem lookLast (w b : N M) : look (pushN w b) (lo w) = b := by
  unfold look pushN
  rw [lo_cp,hi_cp,pred_s,(cut_le _ _).mpr (IU823FO.refl _),pop,
    iter_zero _ (s:=fun _ x => hi x) (fun _ h => h.hi),lo_cp]

theorem lookPrev (w b : N M) (h : n < lo w) :
    look (pushN w b) n = look w n := by
  unfold look pushN
  rw [lo_cp,hi_cp,pred_s,cutstep h,pop_shift,hi_cp]

def runAt (x : Real M) (i : N M) :=
  view M (pick M.empty (fun z => z = (view M z).v ∧ Evaluated x (view M z) i))

theorem runD {x : Γ → Real M} {i : Γ → N M} (a : RV A x) (b : Num A i) :
    RV A (fun t => runAt (x t) (i t)) := by
  apply RV.view
  apply V.pick (r:=fun t z => z = (view M z).v ∧ Evaluated (x t) (view M z) (i t)) (V.const _)
  exact D.and (by fr) (definable_evaluated a.up (RV.view (V.last _)) b.up)

theorem can_run (x y : Real M) (h : TLe y x) : ∃ i, runAt x i = y := by
  obtain ⟨i,v⟩ := (indexed_iff _ _).mpr h
  have p : y.v = (view M y.v).v ∧ Evaluated x (view M y.v) i := by rw [view_eq]; exact ⟨rfl,v⟩
  refine ⟨i,?_⟩
  rw [runAt,pick_spec (p:=fun z => z = (view M z).v ∧ Evaluated x (view M z) i)
    p (fun z e => e.1.trans (congrArg Real.v (indexed_unique e.2 v))),view_eq]

theorem tag_bound {p : M.obj} (h : FiniteIn M F) :
    ∃ b : N M, ∀ i, M.mem i F → slot M p i < b := by
  apply finite_induction h (fun U => ∃ b : N M, ∀ i, M.mem i U → slot M p i < b)
  · unfold slot; cp223
  · exact ⟨0,fun _ q => (M.empty_spec _ q).elim⟩
  rintro U _ ⟨b,e⟩ j _
  refine ⟨S (plus b (slot M p j)),?_⟩
  intro i hi
  rcases (inserted _ _ _ _).mp hi with q|rfl
  · exact ltS.mpr (ll (le_of_lt (e _ q)) (leP _ _))
  exact ltS.mpr (leQ _ _)

def prog (x y : Real M) := pick (0 : N M) (Smallest (fun i => runAt x i = y))

theorem progD {x y : Γ → Real M} (h : RV A x) (k : RV A y) :
    Num A (fun t => prog (x t) (y t)) := by
  apply Num.pick (r:=fun t => Smallest (fun i => runAt (x t) i = y t))
  unfold Smallest
  have x2 := h.up.up
  have y2 := k.up.up
  repeat' first | with_reducible apply Plan.eqReal | with_reducible apply runD | with_reducible apply RV.up | cp223step
  all_goals assumption

theorem prog_run (x y : Real M) (h : TLe y x) : runAt x (prog x y) = y := by
  obtain ⟨k,v⟩ := least (P:=fun n => runAt x n = y)
    (Plan.eqReal (runD (RV.const _) (by fo)) (RV.const _)) (can_run x y h)
  rw [prog,pick_spec v (fun _ f => f.eq v)]
  exact v.1

namespace Plan
variable (P : Plan M)

/-- One internal word stores a program for each supporting row of
this output. The word may have nonstandard length. -/
theorem codes (hj : M.mem j P.J) (h : P.clean j z)
    (x : Real M) (a : P.out j z = degree x) :
    ∃ b, ∀ i, M.mem i (P.suppAt j) →
      runAt x (look b (slot M P.p i)) = row M z (P.pos j i) := by
  obtain ⟨n,d⟩ := tag_bound (p:=P.p) (P.reads.2 _ hj).1.2
  let f := fun k => prog x (row M z (cp (P.tag j) k).v)
  have u : Inside f := graph_exists (by apply progD (RV.const _); unfold row; fu)
  refine ⟨tab n f,?_⟩
  intro i hi
  rw [look_tab u (d _ hi)]
  apply prog_run
  obtain ⟨y,e,g⟩ := ((h.1 i).mp hi).2
  have p : TLe (row M (copy M P.I P.p (P.tag j) z) i) x :=
    (join_r _ _).trans (g.trans ((degree_eq _ _).mp (e.trans a)).1)
  unfold copy at p
  rw [sel_at (vaddr _ _ _) _ ((h.1 i).mp hi).1] at p
  exact p

end Plan
end IU223FO.Path
