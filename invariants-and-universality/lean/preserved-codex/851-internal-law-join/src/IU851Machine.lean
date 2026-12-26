import IU851Compare
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

theorem plays {f : M.obj} : IU845.Plays M.omega f ↔ Graph (val M f) f := by
  constructor
  · intro p
    have i := maps.mp p
    have e (n : N M) : (val M f n).v = read M f n.v := by
      let k : N M := ⟨_,i.2 _ n.ok⟩
      exact congrArg N.v (asN_v k)
    intro t
    rw [i.1]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,by rw [e]⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,n.ok,by rw [e]⟩
  · intro g
    have e (n : N M) : read M f n.v = (val M f n).v := by
      apply pick_spec (p:=M.atPair f n.v) ((g _).mpr ⟨n,rfl⟩)
      intro b u
      obtain ⟨k,eq⟩ := (g _).mp u
      obtain ⟨s,t⟩ := op_inj (M:=M) eq
      rw [N.ext s]; exact t
    refine maps.mpr ⟨fun t => ?_,fun x hx => ?_⟩
    · rw [g]
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨_,n.ok,by rw [e]⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,congrArg (M.ordered x) (e ⟨x,hx⟩)⟩
    · exact (e ⟨x,hx⟩).symm ▸ (val M f ⟨x,hx⟩).ok

theorem move_eq {x y : M.obj} (px : IU845.Plays M.omega x)
    (py : IU845.Plays M.omega y) (i : N M) :
    IU845.SameMove i.v x y ↔ val M x i = val M y i := by
  have ex := plays.mp px
  have ey := plays.mp py
  constructor
  · intro s
    have h := (s _).mp ((edge845 x _ _).mpr ((ex _).mpr ⟨i,rfl⟩))
    obtain ⟨j,e⟩ := (ey _).mp ((edge845 _ _ _).mp h)
    obtain ⟨t,u⟩ := op_inj (M:=M) e
    exact (N.ext u).trans (congrArg _ (N.ext t).symm)
  intro e v
  rw [edge845,edge845]
  unfold Sets.atPair
  rw [ex,ey]
  constructor
  · rintro ⟨j,p⟩
    obtain ⟨q,r⟩ := op_inj (M:=M) p
    exact ⟨i,by rw [r,←N.ext q,e]⟩
  · rintro ⟨j,p⟩
    obtain ⟨q,r⟩ := op_inj (M:=M) p
    exact ⟨i,by rw [r,←N.ext q,e]⟩

/-- Unroll a history strategy using the moves of one opponent column. -/
def playMove (s : Fn M) (t : Prop) (i h x : N M) :=
  if t then s (cp i h) else s (cp (cp i h) x)

def advance (s : Fn M) (t : Prop) (x : Fn M) (i h : N M) :=
  let a := playMove s t i h (x i)
  cp h (if t then cp a (x i) else cp (x i) a)

def state (s : Fn M) (t : Prop) (x : Fn M) := iter 0 (advance s t x)
def ans (s : Fn M) (t : Prop) (x : Fn M) (i : N M) :=
  playMove s t i (state s t x i) (x i)

variable {s x y : Fn M} {Γ : Type u} {A : Ctx M Γ}
    {p : Γ → Fn M} {i j : Γ → N M}

theorem advanceD (t : Prop) (hs : Inside s) (u : FnV A p) (a : Num A i) (b : Num A j) :
    Num A (fun z => advance s t (p z) (i z) (j z)) := by
  by_cases e : t
  · simp only [advance,playMove,ite_eq_left e]
    exact b.cp (((FnV.fixed hs).call (a.cp b)).cp (u.call a))
  · simp only [advance,playMove,ite_eq_right e]
    exact b.cp ((u.call a).cp ((FnV.fixed hs).call ((a.cp b).cp (u.call a))))

theorem advances (t : Prop) (hs : Inside s) (hx : Inside x) : Step (advance s t x) :=
  fun a b => advanceD t hs (FnV.fixed hx) a b

theorem stateD (t : Prop) (hs : Inside s) (u : FnV A p) (a : Num A i) :
    Num A (fun z => state s t (p z) (i z)) :=
  Num.iter (s:=fun z => advance s t (p z)) (Num.const 0) a
    (advanceD t hs u.up.up (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem ansD (t : Prop) (hs : Inside s) (u : FnV A p) :
    FnV A (fun z => ans s t (p z)) := by
  let a := Num.norm (V.last A)
  have b := stateD t hs u.up a
  unfold FnV ans playMove
  by_cases e : t
  · simp only [ite_eq_left e]; exact (FnV.fixed hs).call (a.cp b)
  · simp only [ite_eq_right e]; exact (FnV.fixed hs).call ((a.cp b).cp (u.up.call a))

theorem answer_internal (t : Prop) (hs : Inside s) (hx : Inside x) :
    Inside (ans s t x) :=
  (ansD t hs (FnV.fixed (A:=base M) hx)).internal M.empty

theorem same_state (t : Prop) (hs : Inside s) (hx : Inside x) (hy : Inside y)
    (n : N M) (h : ∀ k, k < n → x k = y k) : state s t x n = state s t y n := by
  have eq (i : N M) : i ≤ n → state s t x i = state s t y i := by
    apply D.ind (r:=fun i => i ≤ n → state s t x i = state s t y i) _ _ _ i
    · apply D.imp (by fo)
      exact (stateD t hs (FnV.fixed hx) (Num.norm (V.root M))).eq
        (stateD t hs (FnV.fixed hy) (Num.norm (V.root M)))
    · intro _
      exact (iter_zero _ (advances t hs hx)).trans (iter_zero _ (advances t hs hy)).symm
    intro j ih a
    have k := Sle.mp a
    have r := ih (le_of_lt k)
    unfold state at *
    rw [iter_succ _ (advances t hs hx),iter_succ _ (advances t hs hy),r]
    unfold advance; rw [h _ k]
  exact eq n (IU823FO.refl n)

theorem answer_causal (t : Prop) (hs : Inside s) (hx : Inside x) (hy : Inside y)
    (n : N M) (h : ∀ k, k < n → x k = y k) (e : t ∨ x n = y n) :
    ans s t x n = ans s t y n := by
  unfold ans playMove
  rw [same_state t hs hx hy n h]
  rcases e with e|e
  · simp only [ite_eq_left e]
  · rw [e]

theorem answer_first (hs : Inside s) (hx : Inside x) (n : N M) :
    ans s True x n = s (cp n (history (ans s True x) x n)) := by
  have st : Step (advance s True x) := advances True hs hx
  rw [hist_eq (ans s True x) x (iterate_inside 0 st) (iter_zero _ st) (fun j => by rw [iter_succ 0 st j]; simp only [advance,ans,state,ite_true])]
  simp only [ans,state,playMove,ite_true]

theorem answer_second (hs : Inside s) (hx : Inside x) (n : N M) :
    ans s False x n = s (cp (cp n (history x (ans s False x) n)) (x n)) := by
  have st : Step (advance s False x) := advances False hs hx
  rw [hist_eq x (ans s False x) (iterate_inside 0 st) (iter_zero _ st) (fun j => by rw [iter_succ 0 st j]; simp only [advance,ans,state,ite_false])]
  simp only [ans,state,playMove,ite_false]

end IU851.Join
