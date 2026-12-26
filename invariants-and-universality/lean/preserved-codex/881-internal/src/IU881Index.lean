import IU881Leading
/-! The internal lower Turing cone has a single internal numerical enumeration.
The finite-program addresses here are tab-codes from the public machine. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open IU823FO.Machine
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}

private theorem paired {a b c d : N M} : cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩
private theorem succEq {a b : N M} : S a = S b ↔ a = b :=
  ⟨injS,congrArg S⟩

set_option maxHeartbeats 8000000 in
private theorem row_unique {o a b : Fn M} {F G : M.obj} {n r : N M}
    (eq : ∀ i, i < n → entry M F i = entry M G i)
    (u : Row o F n r a) (v : Row o G n r b) : a = b := by
  have one : (1 : N M) = S 0 := rfl
  have zeroS (i : N M) : (0 : N M) ≠ S i := Ne.symm (sn _)
  rcases u with ⟨rfl,h⟩|⟨rfl,h⟩|⟨x,rfl,h⟩|
    ⟨x,hx,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩|
    ⟨x,y,hx,hy,⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩|⟨x,y,z,hx,hy,hz,rfl,h⟩ <;>
    rcases v with ⟨e,k⟩|⟨e,k⟩|⟨x',e,k⟩|
      ⟨x',_,⟨e,k⟩|⟨e,k⟩|⟨e,k⟩|⟨e,k⟩⟩|
      ⟨x',y',_,_,⟨e,k⟩|⟨e,k⟩|⟨e,k⟩⟩|⟨x',y',z',_,_,_,e,k⟩ <;>
    simp only [paired,one,succEq,sn,zeroS,true_and,false_and] at e
  all_goals
    try exact h.trans k.symm
  all_goals
    first | obtain ⟨rfl,rfl,rfl⟩ := e | obtain ⟨rfl,rfl⟩ := e | obtain rfl := e
  all_goals
    try rw [eq x hx] at h
    try rw [eq y hy] at h
    try rw [eq z hz] at h
    try exact h.trans k.symm
  funext j
  exact Smallest.eq (P:=fun t => entry M G x (cp j t) = 0) (h j) (k j)


def RunsAt (M : Model.{u}) (o : Real M) (c : N M) (x : Real M) :=
  ∃ (n k : N M) (P F : M.obj), c = cp k (tab n (val M P)) ∧ k < n ∧
    (∀ j, j < n → Row (bit o) F j (val M P j) (entry M F j)) ∧
    bit x = entry M F k

private theorem run_unique {o x y : Real M} {c : N M}
    (a : RunsAt M o c x) (b : RunsAt M o c y) : x = y := by
  obtain ⟨n,k,P,F,rfl,hk,u,e⟩ := a
  obtain ⟨m,l,Q,G,t,_,v,f⟩ := b
  obtain ⟨rfl,t'⟩ := cp_inj t
  obtain ⟨rfl,_⟩ := cp_inj t'
  have uv (j) (hj : j < n) : val M P j = val M Q j := by
    rw [← look_tab (fnVal M P) hj,t',look_tab (fnVal M Q) hj]
  have d : ∀ j, j < n → entry M F j = entry M G j := by
    apply D.ind (r:=fun i => i ≤ n → ∀ j, j < i → entry M F j = entry M G j) _ _ _ n (refl _)
    · unfold entry; fg
    · exact fun _ j h => (lt0 j h).elim
    · intro i ih hi j hj
      have hin := Sle.mp hi
      specialize ih (le_of_lt hin)
      rcases ltS.mp hj with rfl|h
      · have w := u _ hin
        rw [uv _ hin] at w
        exact row_unique ih w (v _ hin)
      · exact ih _ h
  exact Real.by_bit fun j => congrFun (e.trans ((d _ hk).trans f.symm)) j

set_option maxHeartbeats 8000000 in
theorem runsAtD (u : RV A r) (v : Num A i) (w : RV A s) :
    D A (fun a => RunsAt M (r a) (i a) (s a)) := by
  unfold RunsAt
  apply D.exN; apply D.exN; apply D.ex; apply D.ex; apply D.and
  · fpure; apply Num.tab <;> fg
  apply D.and; · fd
  apply D.and
  · apply D.allN; apply D.imp; · fd
    obtain ⟨o,ho,e⟩ := u.bit.repr
    simp only [show ∀ x, bit (r x) = val M (o x) from fun x => congrFun e x]
    unfold Row entry
    fx
  · apply D.fnEq
    apply Num.eq
    · exact bitV w.up.up.up.up.up (Num.norm (V.last _))
    · unfold entry; fd

def downReal (M : Model.{u}) (o : Real M) (c : N M) :=
  view M (pick M.empty fun s => ∃ x : Real M, s = x.v ∧ RunsAt M o c x)

theorem downV (u : RV A r) (v : Num A i) :
    RV A (fun a => downReal M (r a) (i a)) := by
  unfold downReal
  apply RV.view; apply V.pick (V.const _)
  apply D.exR; apply D.and; · sets881
  exact runsAtD u.up.up v.up.up (RV.view (V.last _))

theorem down_surj {x o : Real M} (h : TLe x o) : ∃ c, downReal M o c = x := by
  obtain ⟨_,n,k,P,F,_,hk,_,e,b⟩ := (degree_order_iff x o).mp h
  have u : RunsAt M o (cp k (tab n (val M P))) x :=
    ⟨n,k,P,F,rfl,hk,fun j hj => (e _ hj).2,b⟩
  refine ⟨cp k (tab n (val M P)),?_⟩
  exact (congrArg (view M) (pick_spec (b:=M.empty)
    (p:=fun s => ∃ y : Real M, s = y.v ∧ RunsAt M o (cp k (tab n (val M P))) y)
    ⟨x,rfl,u⟩ (by rintro _ ⟨y,rfl,h'⟩; exact congrArg Real.v (run_unique h' u)))).trans
      (view_eq _)
end IU881
