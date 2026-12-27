import IU891TimedZF
import IU881Sets
import IU823Runs

/-! A native strategy acts on one full opponent graph by internal
    iteration. true means that the strategy plays first in each round. -/
open IU823FO IU881 Classical
open IU.SmallTests (OP Get MapTo PowerOf ProductOf AgreeBefore SameAt FirstStrategy SecondStrategy)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
variable {M : Model.{u}}

variable {s x y : Fn M} {Γ : Type u} {A : Ctx M Γ} {v : Γ → Fn M}

def update (first : Bool) (s x : Fn M) (i h : N M) :=
  if first then cp h (cp (s (cp i h)) (x i))
  else cp h (cp (x i) (s (cp (cp i h) (x i))))

def past (first : Bool) (s x : Fn M) := iter 0 (update first s x)

def answer (first : Bool) (s x : Fn M) (i : N M) :=
  if first then s (cp i (past first s x i))
  else s (cp (cp i (past first s x i)) (x i))

theorem update_step (first : Bool) (hs : Inside s) (hx : Inside x) :
    Step (update first s x) := by
  intro Γ A i j di dj
  have a := FnV.fixed (A:=A) hs
  have b := (FnV.fixed hx).call di
  cases first
  · exact dj.cp (b.cp (a.call ((di.cp dj).cp b)))
  · exact dj.cp ((a.call (di.cp dj)).cp b)

theorem pastV (first : Bool) (hs : Inside s) (hv : FnV A v) :
    FnV A (fun a => past first s (v a)) := by
  obtain ⟨_,rfl⟩ := hs.repr
  obtain ⟨f,hf,rfl⟩ := hv.repr
  unfold FnV past
  apply Num.iter <;> fd
  cases first <;> simp [update] <;> fd

theorem answerV (first : Bool) (hs : Inside s) (hv : FnV A v) :
    FnV A (fun a => answer first s (v a)) := by
  have n := Num.norm (V.last A)
  have a := (pastV first hs hv).up.call n
  have b := FnV.fixed (A:=A.up) hs
  cases first
  · exact b.call ((n.cp a).cp (hv.up.call n))
  · exact b.call (n.cp a)

theorem past_inside (first : Bool) (hs : Inside s) (hx : Inside x) :
    Inside (past first s x) :=
  (pastV first hs (FnV.fixed (A:=base M) hx)).internal M.empty

theorem answer_inside (first : Bool) (hs : Inside s) (hx : Inside x) :
    Inside (answer first s x) :=
  (answerV first hs (FnV.fixed (A:=base M) hx)).internal M.empty

theorem past_agree (first : Bool) (hs : Inside s) (hx : Inside x) (hy : Inside y)
    (n : N M) (u : ∀ j, j < n → x j = y j) : past first s x n = past first s y n := by
  have ax : Step (update first s x) := update_step first hs hx
  have ay : Step (update first s y) := update_step first hs hy
  apply D.ind (r:=fun k => k ≤ n → past first s x k = past first s y k) _ _ _ n (refl n)
  · rw [← (past_inside first hs hx).graph.fun_eq,← (past_inside first hs hy).graph.fun_eq]
    fd
  · intro _
    rw [past,past,iter_zero _ ax,iter_zero _ ay]
  · intro k ih e
    have z := Sle.mp e
    have h := ih (le_of_lt z)
    unfold past at h ⊢
    rw [iter_succ _ ax,iter_succ _ ay,h]
    unfold update
    rw [u k z]

theorem first_obeys (hs : Inside s) (hx : Inside x) (i : N M) :
    answer true s x i = s (cp i (history (answer true s x) x i)) := by
  have st : Step (update true s x) := update_step true hs hx
  have h := hist_calc (answer_inside true hs hx) hx (past_inside true hs hx)
    (iter_zero _ st) (fun j => iter_succ _ st j) i
  rw [h]
  rfl

theorem second_obeys (hs : Inside s) (hx : Inside x) (i : N M) :
    answer false s x i = s (cp (cp i (history x (answer false s x) i)) (x i)) := by
  have st : Step (update false s x) := update_step false hs hx
  have h := hist_calc hx (answer_inside false hs hx) (past_inside false hs hx)
    (iter_zero _ st) (fun j => iter_succ _ st j) i
  rw [h]
  rfl

end IU891.Timed
