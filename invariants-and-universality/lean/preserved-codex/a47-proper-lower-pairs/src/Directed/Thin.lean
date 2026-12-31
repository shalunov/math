import Directed.Obstruction
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace ThinRows

/-- An array of infinite lists in the model. Each degree comparison
is made on the actual entry selected at a preceding stage. -/
abbrev Matrix (M : Model.{u}) := N M → N M → Real M
def Named (F : Matrix M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {p q : Γ → N M}, Num A p → Num A q →
    RV A (fun x => F (p x) (q x))
def Distinct (F : Matrix M) (i : N M) :=
  ∀ j k, degree (F i j) = degree (F i k) → j = k

variable (F : Matrix M)
def occupied (r h k i : N M) :=
  i < r ∧ degree (F (lo i) (IU823FO.look (cp r h) i)) = degree (F (lo r) k)
def free (r h k : N M) := ¬∃ i, occupied F r h k i
def choose (r h : N M) := minim (free F r h)
def step (r h : N M) := cp (choose F r h) h
def response (r : N M) := choose F r (iter 0 (step F) r)

variable {F : Matrix M} {r v : Γ → N M}
theorem occupiedD (d : Named F) (a : Num A p) (b : Num A q) (c : Num A r) (e : Num A v) :
    D A (fun z => occupied F (p z) (q z) (r z) (v z)) :=
  (e.lt a).and ((V.degree (d e.lo ((a.cp b).look e))).eq (V.degree (d a.lo c)))

theorem freeD (d : Named F) (a : Num A p) (b : Num A q) (c : Num A r) :
    D A (fun z => free F (p z) (q z) (r z)) := by
  apply D.neg
  apply D.exN
  exact occupiedD d a.up b.up c.up (Num.norm (V.last _))

theorem chooseD (d : Named F) (a : Num A p) (b : Num A q) :
    Num A (fun z => choose F (p z) (q z)) :=
  minD (P:=fun z => free F (p z) (q z)) (freeD d a.up b.up (Num.norm (V.last _)))

theorem stepD (d : Named F) : Step (step F) := fun a b => (chooseD d a b).cp b

theorem responseD (d : Named F) : Inside (response F) := by
  let i := Num.norm (V.root M)
  apply graph_exists
  exact chooseD d i (Num.iter (s:=fun _ => step F) (Num.const _) i
    (stepD d (Num.norm (V.last _)).up (Num.norm (V.last _))))

theorem fresh (d : Named F) (n h : N M) (u : Distinct F (lo n)) :
    free F n h (choose F n h) := by
  apply (min_spec (P:=free F n h) (fun k => freeD d (Num.const _) (Num.const _) k) ?_).1
  apply Classical.byContradiction
  intro g
  let y := fun k => minim (occupied F n h k)
  have p (k) : occupied F n h k (y k) :=
    (min_spec (P:=occupied F n h k)
      (fun i => occupiedD d (Num.const _) (Num.const _) (Num.const _) i)
      (not_not.mp fun r => g ⟨k,r⟩)).1
  have v : Inside y := graph_exists
    (minD (P:=fun z => occupied F n h (asN M z))
      (occupiedD d (Num.const _) (Num.const _) (Num.norm (V.root M)).up (Num.norm (V.last _))))
  apply nlt (pigeon v (m:=S n) (n:=n) (fun i _ => (p i).1) ?_) (next n)
  intro i j _ _ e
  have a := (p i).2
  rw [e] at a
  exact u i j (a.symm.trans (p j).2)

theorem state (d : Named F) (n : N M) :
    iter 0 (step F) n = stack (response F) n := by
  apply D.ind (r:=fun n => iter 0 (step F) n = stack (response F) n) _ _ _ n
  · let j := Num.norm (V.root M)
    have r := responseD d
    have h := Num.iter (s:=fun _ => step F) (Num.const 0) j
      (stepD d (Num.norm (V.last _)).up (Num.norm (V.last _)))
    exact h.eq (j.tab (FnV.fixed r)).hi |>.congr (fun _ => by rw [IU823FO.tab,hi_cp])
  · rw [iter_zero _ (stepD d)]
    exact (iter_zero _ (s:=fun i h => cp (response F i) h)
      (fun i t => ((FnV.fixed (responseD d)).call i).cp t)).symm
  intro i ih
  rw [iter_succ _ (stepD d),stack_s (responseD d),←ih]
  rfl

theorem avoids (d : Named F) (u : Distinct F (lo n)) (l : k < n) :
    degree (F (lo k) (response F k)) ≠ degree (F (lo n) (response F n)) := by
  intro t
  apply fresh d n (iter 0 (step F) n) u
  refine ⟨k,l,?_⟩
  rw [state d,show cp n (stack (response F) n) = IU823FO.tab n (response F) from rfl,
    look_tab (responseD d) l,←state d]
  exact t

def picked (F : Matrix M) (i k : N M) := F i (response F (cp i k))

theorem separate (d : Named F) (u : Distinct F i) (v : Distinct F j)
    (t : degree (picked F i k) = degree (picked F j l)) : i = j ∧ k = l := by
  have a : Distinct F (lo (cp i k)) := by rw [lo_cp];exact u
  have b : Distinct F (lo (cp j l)) := by rw [lo_cp];exact v
  rcases total (cp i k) (cp j l) with (e|e)|e
  · exact cp_inj e
  · exact False.elim (avoids d b e (by rw [lo_cp,lo_cp];exact t))
  exact False.elim (avoids d a e (by rw [lo_cp,lo_cp];exact t.symm))

end ThinRows
end Directed
