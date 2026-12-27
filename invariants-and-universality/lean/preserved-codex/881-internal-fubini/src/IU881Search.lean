import IU881Iterate
/-! Bounded simulation of least search.  States 0 and 1 respectively
mean still looking and incomplete. The remaining states are final. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}


def tick (v j z : N M) :=
  if z = 0 then (if v = 0 then 1 else if pred v = 0 then S (S j) else 0) else z

def sweep (G : Fn M) (i w j z : N M) := tick (G (cp (cp i j) w)) j z

def searchTest (G : Fn M) (t : N M) :=
  pred (iter 0 (sweep G (lo t) (hi t)) (lo (hi t)))

theorem search_comp (a : Computes o G) : Computes o (searchTest G) := by
  have i := ident (o:=o)
  have z := i.right.right
  have j := i.right.left
  have v := a.ap ((i.left.left.pair j).pair i.left.right)
  exact (loop (s:=fun t => sweep G (lo t) (hi t)) i.right.left (kon _)
    (z.ifz (v.ifz (kon _) (v.prev.ifz j.succ.succ (kon _))) z)).prev

theorem sweep_step (a : Inside G) (i w : N M) : Step (sweep G i w) := by
  intro Γ A j z u v
  have e := (FnV.fixed a).call (((Num.const i).cp u).cp (Num.const w))
  exact Num.cond (v.eq (Num.const _))
    (Num.cond (e.eq (Num.const _)) (Num.const _)
      (Num.cond (e.pred.eq (Num.const _)) u.s.s (Num.const _))) v

theorem collected (a : tracks y G f') (d : Inside G) (i k : N M) :
    ∃ m, ∀ n, m ≤ n → ∀ j, j < k → sample G y (cp i j) n ≠ 0 := by
  apply D.ind (r:=fun k => ∃ m, ∀ n, m ≤ n → ∀ j, j < k → sample G y (cp i j) n ≠ 0)
    _ _ _ k
  · obtain ⟨p,rfl⟩ := d.repr
    obtain ⟨q,t⟩ := (bitIn y).repr
    unfold sample Cyl; rw [t]; fw
    apply Num.tab <;> fg
  · exact ⟨0,fun _ _ _ e => (lt0 _ e).elim⟩
  rintro l ⟨m,h⟩
  obtain ⟨n,v⟩ := (a (cp i l)).2
  refine ⟨plus m n,fun r u j w => ?_⟩
  rcases ltS.mp w with rfl|w
  · rw [v r (ll (leQ _ _) u)]; exact sn _
  exact h r (ll (leP _ _) u) j w

def searching (j k : N M) := if k < j then S (S k) else 0

theorem tick_exact (j k b : N M) (zero : j = k → b = 0) (pos : j < k → b ≠ 0) :
    tick (S b) j (searching j k) = searching (S j) k := by
  unfold searching tick
  rcases split_lt k j with t|t
  · rw [ite_eq_left t,ite_eq_right (sn _),ite_eq_left (trans t (next _))]
  rw [ite_eq_right (nlt t),ite_eq_left rfl,ite_eq_right (sn _),pred_s]
  rcases t with rfl|t
  · rw [ite_eq_left (zero rfl),ite_eq_left (next _)]
  rw [ite_eq_right (pos t),ite_eq_right (nlt (Sle.mpr t))]

theorem search_state (a : tracks y G f') (d : Inside G) (i n k : N M)
    (zero : f' (cp i k) = 0) (pos : ∀ j, j < k → f' (cp i j) ≠ 0) (l : N M) :
    let z := iter 0 (sweep G i (Cyl y n)) l
    (z = 1 ∧ ∃ j, j < S k ∧ sample G y (cp i j) n = 0) ∨ z = searching l k := by
  let w := Cyl y n
  let f := iter 0 (sweep G i w)
  let err := ∃ j, j < S k ∧ sample G y (cp i j) n = 0
  have e := @sweep_step _ _ d i w
  apply D.ind (r:=fun l => (f l = 1 ∧ err) ∨ f l = searching l k) _ _ _ l
  · have t := Num.norm (V.root M)
    have u := Num.iter (s:=fun _ => sweep G i w) (Num.const 0) t
      (e (Num.norm (V.last _).up) (Num.norm (V.last _)))
    apply D.or
    · apply D.and (u.eq (Num.const _))
      apply D.exN
      have j := Num.norm (V.last (base M))
      exact (j.lt (Num.const _)).and ((sampleN d y ((Num.const _).cp j) (Num.const n)).eq (Num.const _))
    exact u.eq (Num.cond ((Num.const _).lt t) (Num.const _) (Num.const _))
  · right; rw [show f 0 = 0 from iter_zero _ e,searching,ite_eq_right (lt0 _)]
  intro j h
  have s : f (S j) = tick (sample G y (cp i j) n) j (f j) := iter_succ _ e _
  rw [s]
  rcases h with ⟨u,v⟩|u
  · exact .inl ⟨by rw [u,tick,ite_eq_right nz],v⟩
  rw [u]
  rcases (a (cp i j)).1 n with v|v
  · rcases split_lt k j with t|t
    · right; rw [searching,ite_eq_left t,tick,ite_eq_right (sn _),searching,
        ite_eq_left (trans t (next _))]
    left
    exact ⟨by rw [searching,ite_eq_right (nlt t),tick,ite_eq_left rfl,ite_eq_left v],
      j,ltS.mpr t,v⟩
  right; rw [v]; exact tick_exact j k _ (fun h => h.symm ▸ zero) (pos j)

theorem search_tracks (a : tracks y G f') (d : Inside G)
    (z : ∀ i, f' (cp i (g' i)) = 0 ∧ ∀ j, j < g' i → f' (cp i j) ≠ 0) :
    tracks y (searchTest G) g' := by
  intro i
  have t (n) := search_state a d i n (g' i) (z i).1 (z i).2 n
  have u (n) : sample (searchTest G) y i n =
      pred (iter 0 (sweep G i (Cyl y n)) n) := by
    unfold sample searchTest; rw [lo_cp,hi_cp,Cyl,lo_tab]
  constructor
  · intro n; rw [u]
    rcases t n with ⟨e,_⟩|e
    · rw [e]; exact .inl (pred_s 0)
    rw [e,searching]; split
    · exact .inr (pred_s _)
    exact .inl pred0
  obtain ⟨m,v⟩ := collected a d i (S (g' i))
  refine ⟨plus m (S (g' i)),fun n h => ?_⟩
  rcases t n with ⟨_,j,w,e⟩|e
  · exact (v n (ll (leP _ _) h) j w e).elim
  rw [u,e,searching,ite_eq_left (Sle.mp (ll (leQ _ _) h)),pred_s]

end IU881.Freeze
