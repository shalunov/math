import OptTree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

open IU8111DC IU8111DC.Project
variable {G : M.obj} {r a b : Real M} {k w : N M}
def offered (G : M.obj) (a : Real M) (w c : N M) :=
  lo c ≤ c ∧ stage (entry M G (child w (hi c))) 0 (lo c) a
def pickDigit (G : M.obj) (a : Real M) (w : N M) := hi (minim (offered G a w))

theorem offerD (G : M.obj) (v : RV A x) (u : Num A i) (n : Num A j) :
    D A (fun t => offered G (x t) (i t) (j t)) :=
  (n.lo.le n).and (stageD (entryD (V.const G) (childD u n.hi)) (Num.const 0) n.lo v)

theorem digitD (G : M.obj) (v : RV A x) (u : Num A i) :
    Num A (fun t => pickDigit G (x t) (i t)) :=
  (minD (P:=fun t => offered G (x t) (i t))
    (offerD G v.up u.up (Num.norm (V.last _)))).hi

theorem take_offer (e : ∃ i, hull G (child w i) a) :
    hull G (child w (pickDigit G a w)) a ∧
      ∃ n, ∀ b, Agree a b n → pickDigit G b w = pickDigit G a w := by
  obtain ⟨i,o⟩ := e
  obtain ⟨m,d⟩ := (covered _ _ _).mp o
  have z : offered G a w (cp m i) := by
    rw [offered,lo_cp,hi_cp]
    exact ⟨cpL _ _,d⟩
  let c := minim (offered G a w)
  have u (x : Real M) : LocalPred M (offered G x w) :=
    fun n => offerD G (RV.const x) (Num.const _) n
  have v : Machine.Smallest (offered G a w) c := min_spec (u _) ⟨_,z⟩
  refine ⟨stage_open _ v.1.2,c,?_⟩
  intro b ag
  have vb : Machine.Smallest (offered G b w) c := by
    refine ⟨⟨v.1.1,stageL _ _ _ _ _ (ag.mono v.1.1) v.1.2⟩,?_⟩
    intro j t p
    exact v.2 j t ⟨p.1,stageL _ _ _ _ _
      (fun l t' => (ag l (tll t' (ll p.1 (.inr t)))).symm) p.2⟩
  exact congrArg hi ((min_spec (u b) ⟨c,vb.1⟩).eq vb)

def walk (G : M.obj) (a : Real M) :=
  iter (nilW M) (fun _ w => child w (pickDigit G a w))

theorem walkD (G : M.obj) (v : RV A x) (u : Num A i) :
    Num A (fun t => walk G (x t) (i t)) := by
  apply Num.iter (s:=fun t _ w => child w (pickDigit G (x t) w)) (Num.const _) u
  let w := Num.norm (V.last A.up)
  exact childD w (digitD G v.up.up w)

theorem stepD (G : M.obj) (a : Real M) :
    Step (fun _ w => child w (pickDigit G a w)) :=
  fun _ w => childD w (digitD G (RV.const a) w)

theorem begin_walk (G : M.obj) (a : Real M) : walk G a 0 = nilW M :=
  iter_zero _ (stepD G a)
theorem step_walk (G : M.obj) (a : Real M) (n : N M) :
    walk G a (S n) = child (walk G a n) (pickDigit G a (walk G a n)) :=
  iter_succ _ (stepD G a) _

def traceDigits (G : M.obj) (a : Real M) (n : N M) := pickDigit G a (walk G a n)
theorem traceD (G : M.obj) (v : RV A x) : FnV A (fun t => traceDigits G (x t)) :=
  digitD G v.up (walkD G v.up (Num.norm (V.last _)))
theorem traceIn (G : M.obj) (a : Real M) : Inside (traceDigits G a) :=
  (traceD G (RV.const (A:=base M) a)).internal M.empty

theorem tracePrefix (G : M.obj) (a : Real M) (i : N M) :
    tab i (traceDigits G a) = walk G a i := by
  apply D.ind (r:=fun n => tab n (traceDigits G a) = walk G a n) _ _ _ i
  · let n := Num.norm (V.root M)
    exact (n.tab (FnV.fixed (traceIn G a))).eq (walkD G (RV.const a) n)
  · exact (empty_tab (traceIn G a)).trans (begin_walk _ _).symm
  intro n ih
  rw [next_tab (traceIn G a),ih,step_walk]
  rfl
end IU824Pick
