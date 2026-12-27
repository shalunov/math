import IU882Rotation
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}

def parent (x : N M) :=
  if hi x = 0 then x else cp (opp (lo x)) (hi (pred (hi x)))
def adjust (x y : N M) :=
  if hi x = 0 then y else
    if lo (pred (hi x)) = 0 then turn (lo x) (turn (lo x) y) else turn (lo x) y
def strip (_ z : N M) := cp (parent (lo z)) (adjust (lo z) (hi z))
def advance (n x y : N M) := iter (cp x y) strip n
def rel (x y : N M) := hi (advance (hi x) x y)
def recover (x d : N M) := pick 0 fun y => rel x y = d

theorem dTurn (h : Num A a) (k : Num A b) :
    Num A (fun i => turn (a i) (b i)) := by unfold turn opp lift; fd
theorem dParent (h : Num A a) : Num A (fun i => parent (a i)) := by
  unfold parent opp; fd
theorem dAdjust (h : Num A a) (k : Num A b) :
    Num A (fun i => adjust (a i) (b i)) := by
  unfold adjust
  repeat' first | with_reducible apply dTurn | fo2
theorem stripStep : Step (M:=M) strip :=
  fun _ h => (dParent h.lo).cp (dAdjust h.lo h.hi)
theorem dAdvance (d : Num A a) (e : Num A b) (f : Num A c) :
    Num A (fun i => advance (a i) (b i) (c i)) :=
  Num.iter (s:=fun _ => strip) (e.cp f) d
    (stripStep (Num.norm (V.last _)).up (Num.norm (V.last _)))
theorem dRel (e : Num A b) (f : Num A c) : Num A (fun i => rel (b i) (c i)) :=
  (dAdvance e.hi e f).hi

syntax "adv1" : tactic
macro_rules
  | `(tactic| adv1) => `(tactic| first
    | with_reducible apply dRel | with_reducible apply dAdvance
    | with_reducible apply dAdjust | with_reducible apply dParent | fo6)
macro "adf" : tactic => `(tactic| repeat' adv1)

theorem adv0 (x y : N M) : advance 0 x y = cp x y := iter_zero _ stripStep
theorem advS (n x y : N M) : advance (S n) x y = advance n (parent x) (adjust x y) := by
  apply D.ind (r:=fun i => advance (S i) x y = advance i (parent x) (adjust x y)) _ _ _ n
  · adf
  · rw [adv0,advance,iter_succ _ stripStep,iter_zero _ stripStep]
    simp only [strip,lo_cp,hi_cp]
  · intro i h
    unfold advance at *
    rw [iter_succ _ stripStep,iter_succ (cp (parent x) _) stripStep,h]
    rfl

theorem fixedAdvance (n x y : N M) (h : hi x = 0) : advance n x y = cp x y := by
  apply D.ind (r:=fun i => advance i x y = cp x y) _ (adv0 _ _) _ n
  · adf
  · intro i e; rw [advS]; simpa only [parent,adjust,h,ite_true] using e

theorem parent_lt {x : N M} (h : hi x ≠ 0) : hi (parent x) < hi x := by
  rw [parent,ite_eq_right h,hi_cp]
  rcases casesN (hi x) with k|⟨i,k⟩
  · exact (h k).elim
  rw [k,pred_s,ltS,← split_all i]
  simp only [hi_cp]
  exact cpR _ _

theorem stable (n x y : N M) (h : hi x ≤ n) :
    advance n x y = advance (hi x) x y := by
  apply D.ind (r:=fun m => ∀ i, i ≤ m → ∀ a b, hi a ≤ i → advance i a b = advance (hi a) a b)
    _ _ _ n n (refl _) x y h
  · adf
  · intro i l a b ha
    rw [anti l (zle _)] at ha ⊢; rw [anti ha (zle _)]
  · intro i e u k a b ha
    rcases k with rfl|k
    · by_cases l : hi a = 0
      · rw [fixedAdvance _ _ _ l,fixedAdvance _ _ _ l]
      obtain ⟨j,hj⟩ := (casesN (hi a)).resolve_left l
      have lt := parent_lt l
      rw [hj] at lt
      have jd : j ≤ i := ltS.mp (Sle.mp (show S j ≤ S i from hj ▸ ha))
      rw [advS,hj,advS,e i (refl _) _ _ (ltS.mp (tll (parent_lt l) ha)),
        e j jd _ _ (ltS.mp lt)]
    · exact e u (ltS.mp k) _ _ ha
end IU882.Ray
