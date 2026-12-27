import IU882Relative
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}

theorem shift_rel (s i t y : N M) :
    rel (cp s (lift i t)) y =
      rel (cp (opp s) t) (if i = 0 then turn s (turn s y) else turn s y) := by
  unfold rel
  rw [hi_cp,lift,advS,hi_cp]
  simp only [parent,adjust,hi_cp,lo_cp,sn,ite_false,pred_s]
  have h := stable (cp i t) (cp (opp s) t) (if i = 0 then turn s (turn s y) else turn s y) (by rw [hi_cp]; exact cpR _ _)
  rw [hi_cp] at h
  exact congrArg hi h

def viewAt (s k y : N M) :=
  if k = 0 then y else if k = 1 then turn s y else turn s (turn s y)

theorem rel_view (s k t y : N M) :
    rel (viewAt s k (cp (opp s) t)) (viewAt s k y) = rel (cp (opp s) t) y := by
  unfold viewAt
  split
  · rfl
  split
  · rw [rotA,shift_rel,ite_eq_left rfl,rot3]
  · rw [rotA,rotB,shift_rel,ite_eq_right nz,rot3]

theorem adjust_unique (l d : N M) : ∃ y, adjust l y = d ∧ ∀ z, adjust l z = d → z = y := by
  by_cases a : hi l = 0
  · simp only [adjust,a,ite_true]
    exact ⟨d,rfl,fun _ h => h⟩
  by_cases b : lo (pred (hi l)) = 0
  · simp only [adjust,ite_eq_right a,b,ite_true]
    exact ⟨turn (lo l) d,rot3 _ _,fun z e => (rot3 _ z).symm.trans (congrArg _ e)⟩
  · simp only [adjust,ite_eq_right a,ite_eq_right b]
    exact ⟨turn (lo l) (turn (lo l) d),rot3 _ _,fun z e =>
      (rot3 _ z).symm.trans (congrArg (fun a => turn (lo l) (turn (lo l) a)) e)⟩

theorem inverse_unique (n x d : N M) : ∃ y, hi (advance n x y) = d ∧
    ∀ z, hi (advance n x z) = d → z = y := by
  apply D.ind (r:=fun i => ∀ a, ∃ y, hi (advance i a y) = d ∧
    ∀ z, hi (advance i a z) = d → z = y) _ _ _ n x
  · adf
  · intro a
    refine ⟨d,by rw [adv0,hi_cp],fun _ h => ?_⟩
    rwa [adv0,hi_cp] at h
  · intro i e a
    obtain ⟨v,h,k⟩ := e (parent a)
    obtain ⟨y,p,q⟩ := adjust_unique a v
    refine ⟨y,by rwa [advS,p],fun z u => ?_⟩
    rw [advS] at u
    exact q _ (k _ u)

theorem recovery (x d y : N M) : rel x y = d ↔ y = recover x d := by
  obtain ⟨t,h,k⟩ := inverse_unique (hi x) x d
  rw [recover,pick_spec (p:=fun a => rel x a = d) h k]
  exact ⟨k y,by rintro rfl; exact h⟩

theorem cParent (u : Computes o x) : Computes o (fun i => parent (x i)) :=
  u.right.ifz u ((cOpp u.left).pair u.right.prev.right)
theorem cAdjust (u : Computes o x) (v : Computes o y) :
    Computes o (fun i => adjust (x i) (y i)) :=
  u.right.ifz v (u.right.prev.left.ifz (cTurn u.left (cTurn u.left v)) (cTurn u.left v))
theorem cRel (u : Computes o x) (v : Computes o y) :
    Computes o (fun i => rel (x i) (y i)) :=
  (Computes.loop (s:=fun _ => strip) u.right (u.pair v)
    ((cParent Computes.ident.right.right.left).pair
      (cAdjust Computes.ident.right.right.left Computes.ident.right.right.right))).right

theorem cRecover (u : Computes o x) (v : Computes o y) :
    Computes o (fun i => recover (x i) (y i)) := by
  apply (ceq (cRel (u.ap Computes.ident.left) Computes.ident.right)
    (v.ap Computes.ident.left) (Computes.kon 0) (Computes.kon 1)).search
  intro i
  constructor
  · simp only [lo_cp,hi_cp,recovery,ite_true]
  · intro j e
    simp only [lo_cp,hi_cp,recovery,ite_eq_right (ne_of_lt e)]
    exact nz

def edges (s : Fn M) (i : N M) := rel (s i) (s (S i))
def raw (s : Fn M) := code (edges s)
theorem cEdges (h : Computes o x) : Computes o (edges x) :=
  cRel h (h.ap Computes.ident.succ)

theorem reads_path (h : Inside x) : Computes (bit (raw x)) x := by
  have d := codeRead (cEdges (Computes.self h)).1 (TLe.refl (raw x))
  let F := fun i j => recover j (edges x i)
  have u : Step F := by
    have v := d.1
    obtain ⟨g,k⟩ := v.repr
    intro Γ A i j a b
    unfold F
    rw [k]
    apply Num.pick (r:=fun t y => rel (j t) y = val M g (i t))
    adf
  have e : Computes (bit (raw x)) (iter (x 0) F) :=
    Computes.loop (s:=fun _ => F) Computes.ident (Computes.kon _)
      (cRecover Computes.ident.right.right (d.ap Computes.ident.right.left))
  apply e.cong
  intro n
  apply D.ind (r:=fun i => iter (x 0) F i = x i) _ (iter_zero _ u) _ n
  · obtain ⟨f,a⟩ := e.1.repr
    obtain ⟨g,b⟩ := h.repr
    rw [a,b]; fd
  · intro i l
    rw [iter_succ _ u,l]
    exact ((recovery _ _ _).mp (show rel (x i) (x (S i)) = edges x i from rfl)).symm
end IU882.Ray
