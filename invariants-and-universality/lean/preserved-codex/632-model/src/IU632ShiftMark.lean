import IU632ShiftWord

/-! Locate occurrences of the recurrent prefixes which are not already
the entire canonical suffix. Positions are chosen by internal least search. -/
open IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ.Shift
universe u
variable {M : Model.{u}} {x y : Real M} {n i j r s : N M}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Exact (x : Real M) (j : N M) := ∀ n, Occurs x n (wordsOf x n) j
def Mark (x : Real M) (n j : N M) := Occurs x n (wordsOf x n) j ∧ ¬ Exact x j
def Active (x : Real M) := ∀ n k, ∃ j, k ≤ j ∧ Mark x n j
def pos (x : Real M) (n : N M) := pick 0 (Least (Mark x n))
def len (x : Real M) (n : N M) := offset (pos x n) (pos x (S n))
def block (x : Real M) (n : N M) := tab (len x n) (fun i => bit x (plus (pos x n) i))

section Formula
variable {Γ : Type u} {A : Ctx M Γ} {f : Γ → Real M} {m p : Γ → N M}

theorem d_exact (hf : RV A f) (hm : Num A m) :
    D A (fun t => Exact (f t) (m t)) := by
  unfold Exact
  apply D.allN
  exact d_occurs hf.up (Num.norm (V.last _)) (fnWords hf) hm.up

theorem d_mark (hf : RV A f) (hm : Num A m) (hp : Num A p) :
    D A (fun t => Mark (f t) (m t) (p t)) :=
  (d_occurs hf hm ((fnWords hf).call hm) hp).and (d_exact hf hp).neg

theorem d_active (hf : RV A f) : D A (fun t => Active (f t)) := by
  unfold Active
  apply D.allN
  apply D.allN
  apply D.exN
  apply D.and; · fd
  exact d_mark hf.up.up.up (Num.norm (V.last _).up.up) (Num.norm (V.last _))

theorem numPos (hf : RV A f) (hm : Num A m) :
    Num A (fun t => pos (f t) (m t)) := by
  unfold pos
  apply Num.pick
  unfold Least
  apply D.and (d_mark hf.up hm.up (Num.norm (V.last _)))
  apply D.allN
  apply D.imp; · fd
  exact (d_mark hf.up.up hm.up.up (Num.norm (V.last _))).neg

theorem numLen (hf : RV A f) (hm : Num A m) :
    Num A (fun t => len (f t) (m t)) := by
  unfold len offset
  apply Num.pick
  exact (numPos hf.up hm.up.s).eq ((numPos hf.up hm.up).add (Num.norm (V.last _)))

theorem numBlock (hf : RV A f) (hm : Num A m) :
    Num A (fun t => block (f t) (m t)) :=
  (numLen hf hm).tab (numBit hf.up ((numPos hf hm).up.add (Num.norm (V.last _))))

end Formula

theorem pos_inside (x : Real M) : Inside (pos x) :=
  graph_exists (numPos (.const x) (Num.norm (V.root M)))

theorem read_block (h : i < len x n) : look (block x n) i = bit x (plus (pos x n) i) :=
  look_tab (a:=fun k => bit x (plus (pos x n) k))
    (graph_exists (numBit (.const x) ((Num.const _).add (Num.norm (V.root M))))) h

theorem Aligned.mark (g : Aligned x y r s) (n : N M) : Mark x n r ↔ Mark y n s := by
  unfold Mark Exact
  rw [g.words]
  exact and_congr (g.occurs _ _) (not_congr (forall_congr' fun _ => g.occurs _ _))

theorem Aligned.active (g : Aligned x y r s) (h : Active x) : Active y := by
  intro m k
  obtain ⟨j,hj,u⟩ := h m (plus r k)
  obtain ⟨a,rfl⟩ := delta (ll (leP _ _) hj)
  exact ⟨_,ll (add_cancel_le hj) (leQ _ _),((g.move a).mark m).mp u⟩

theorem inactive_exact (h : ¬ Active x) : ∃ j, Exact x j := by
  apply Classical.byContradiction
  intro no
  apply h
  intro m k
  obtain ⟨j,hj,u⟩ := recurrent x m k
  exact ⟨j,hj,u,fun e => no ⟨j,e⟩⟩

theorem Active.least (h : Active x) (n : N M) : Least (Mark x n) (pos x n) := by
  obtain ⟨j,_,u⟩ := h n 0
  obtain ⟨a,ha⟩ := least_exists (p:=Mark x n)
    (d_mark (.const x) (Num.const _) (Num.norm (V.root M))) ⟨j,u⟩
  have e : pos x n = a := pick_spec ha (fun _ v => anti (Least.le v ha.1) (ha.le v.1))
  rwa [e]

theorem Active.mono (h : Active x) (u : i ≤ j) : pos x i ≤ pos x j :=
  (h.least i).le ⟨occ_down u (h.least j).1.1,(h.least j).1.2⟩

theorem Active.advance (h : Active x) (n : N M) :
    pos x (S n) = plus (pos x n) (len x n) := by
  obtain ⟨a,e⟩ := delta (h.mono (le_of_lt (next n)))
  rw [len,e,offset_eq]

/-- At position i either the entire suffix matches, which excludes i by
definition, or a particular finite prefix rules it out from then on. -/
private theorem excluded (x : Real M) (i : N M) :
    ∃ n, ∀ j, n ≤ j → ¬ Mark x j i := by
  by_cases h : Exact x i
  · exact ⟨0,fun _ _ m => m.2 h⟩
  apply Classical.byContradiction
  intro no
  apply h
  intro n
  apply Classical.byContradiction
  intro bad
  exact no ⟨n,fun _ u m => bad (occ_down u m.1)⟩

theorem Active.escape (h : Active x) (r : N M) : ∃ n, ∀ j, n ≤ j → r ≤ pos x j := by
  apply D.ind (r:=fun a => ∃ n, ∀ j, n ≤ j → a ≤ pos x j) _ ⟨0,fun _ _ => zle _⟩ _ r
  · rw [← (pos_inside x).graph.fun_eq]; fd
  rintro i ⟨n,hn⟩
  obtain ⟨m,hm⟩ := excluded x i
  refine ⟨plus n m,fun j hj => Sle.mpr ?_⟩
  rcases hn j (ll (leP _ _) hj) with e|lt
  · exact (hm j (ll (leQ _ _) hj) (e.symm ▸ (h.least j).1)).elim
  · exact lt

theorem Aligned.positions (g : Aligned x y r s) (hx : Active x) (hy : Active y)
    (hr : r ≤ pos x n) (hs : s ≤ pos y n) :
    ∃ i, pos x n = plus r i ∧ pos y n = plus s i := by
  obtain ⟨u,eu⟩ := delta hr
  obtain ⟨v,ev⟩ := delta hs
  have ux := (hx.least n).1
  have vy := (hy.least n).1
  rw [eu] at ux
  rw [ev] at vy
  have t := (hx.least n).le (((g.move v).mark n).mpr vy)
  have l := (hy.least n).le (((g.move u).mark n).mp ux)
  rw [eu] at t
  rw [ev] at l
  obtain rfl := anti (add_cancel_le t) (add_cancel_le l)
  exact ⟨u,eu,ev⟩

theorem Aligned.block_eq (g : Aligned x y r s) (hx : Active x) (hy : Active y)
    (hr : r ≤ pos x n) (hs : s ≤ pos y n) : block x n = block y n := by
  obtain ⟨i,ex,ey⟩ := g.positions hx hy hr hs
  obtain ⟨j,fx,fy⟩ := g.positions hx hy
    (ll hr (hx.mono (le_of_lt (next n)))) (ll hs (hy.mono (le_of_lt (next n))))
  have lx := hx.advance n
  have ly := hy.advance n
  rw [ex,fx,plusAssoc] at lx
  rw [ey,fy,plusAssoc] at ly
  have e : len x n = len y n := cancel ((cancel lx).symm.trans (cancel ly))
  unfold block
  rw [e,ex,ey]
  exact congrArg (tab _) (funext (g.move i))

end InvariantsUniversality.Chapter6.InternalJ.Shift
