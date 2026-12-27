import IU225Capital
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Avoid
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

/-- One internal sequence of cylinder tests. Positions of a sparse
test are given by membership of the tagged pair (j,i) in sites. -/
structure Watch (M : Model.{u}) where
  active : M.obj
  lens : M.obj
  sites : M.obj
  bits : M.obj

variable {x y z : M.obj} {n m b j : N M} {Γ : Type u} {A : Ctx M Γ}
def Agree (x y : M.obj) (n : N M) := ∀ i : N M, i < n → (Has x i ↔ Has y i)
theorem Agree.short (u : Agree x y (S n)) : Agree x y n :=
  fun _ h => u _ (trans h (IU823FO.next _))
theorem Agree.symm (u : Agree x y n) : Agree y x n := fun _ h => (u _ h).symm

namespace Watch
variable (w : Watch M)
def len (j : N M) := val M w.lens j
def used (j i : N M) := Has w.sites (cp j i)
def wins (j : N M) (x : M.obj) (i : N M) := (Has x i ↔ Has w.bits (cp j i))
def change (j : N M) (x : M.obj) (i t : N M) :=
  if w.used j i then if w.wins j x i then twice t else 0 else t
def start (j b : N M) :=
  if Has w.active j then powTwo (cut b (w.len j)) else 0
def stake (x : M.obj) (n b j : N M) := iter (w.start j b) (w.change j x) n
def book (x : M.obj) (n b m : N M) :=
  iter 0 (fun i t => plus t (w.stake x n b i)) m

theorem stakeV {f : Γ → M.obj} {n b j : Γ → N M}
    (u : V A f) (v : Num A n) (l : Num A b) (a : Num A j) :
    Num A (fun t => w.stake (f t) (n t) (b t) (j t)) := by
  unfold stake start len change used twice Has powTwo; fx
  unfold wins Has; fx
theorem stage (x : M.obj) (j : N M) : Step (w.change j x) := by
  intro C D i k u v
  unfold change used twice Has; fd
  unfold wins Has; fd
theorem bookV {f : Γ → M.obj} {n b m : Γ → N M}
    (u : V A f) (v : Num A n) (l : Num A b) (a : Num A m) :
    Num A (fun t => w.book (f t) (n t) (b t) (m t)) := by
  unfold book
  apply Num.iter (Num.const _) a; apply Num.add; · fd
  apply stakeV <;> fd

theorem stakeZ (x : M.obj) (b j : N M) : w.stake x 0 b j = w.start j b :=
  iter_zero _ (w.stage x j)
theorem stakeS (x : M.obj) (n b j : N M) :
    w.stake x (S n) b j = w.change j x n (w.stake x n b j) :=
  iter_succ _ (w.stage x j) _
theorem bookStep (x : M.obj) (n b : N M) :
    Step (fun i t => plus t (w.stake x n b i)) :=
  fun u v => v.add (w.stakeV (V.const _) (Num.const _) (Num.const _) u)
theorem bookZ (x : M.obj) (n b : N M) : w.book x n b 0 = 0 :=
  iter_zero _ (w.bookStep x n b)
theorem bookS (x : M.obj) (n b m : N M) :
    w.book x n b (S m) = plus (w.book x n b m) (w.stake x n b m) :=
  iter_succ _ (w.bookStep x n b) _
syntax "funds" : tactic
macro_rules
 | `(tactic| funds) => `(tactic| repeat' first
    | with_reducible apply bookV | with_reducible apply stakeV | fo4)

theorem book_start (x : M.obj) (b m : N M) : w.book x 0 b m = cost w.active w.lens b m := by
  apply D.ind (r:=fun m => w.book x 0 b m = cost w.active w.lens b m) _ _ _ m
  · unfold cost Has powTwo; funds
  · rw [bookZ,costZ]
  · intro i ih; rw [bookS,stakeZ,start,costS,ih]; unfold len; split <;> simp

theorem stake_le (x : M.obj) (n b : N M) (h : j < m) : w.stake x n b j ≤ w.book x n b m := by
  apply D.ind (r:=fun m => j < m → w.stake x n b j ≤ w.book x n b m) _ _ _ m h
  · funds
  · exact fun e => (lt0 _ e).elim
  · intro k ih v; rw [bookS]
    rcases ltS.mp v with rfl|u
    · exact leQ _ _
    · exact ll (ih u) (leP _ _)

theorem stake_eq (a : Agree x y n) (b j : N M) :
    w.stake x n b j = w.stake y n b j := by
  apply D.ind (r:=fun n => Agree x y n → w.stake x n b j = w.stake y n b j) _ _ _ n a
  · unfold Agree Has; funds
  · intro _; rw [stakeZ,stakeZ]
  · intro i ih h
    rw [stakeS,stakeS,ih h.short]
    have eq : w.wins j x i = w.wins j y i := propext (iff_congr (h _ (IU823FO.next i)) Iff.rfl)
    unfold change
    simp only [eq]

theorem book_eq (a : Agree x y n) (b m : N M) : w.book x n b m = w.book y n b m := by
  apply D.ind (r:=fun m => w.book x n b m = w.book y n b m) _ _ _ m
  · funds
  · rw [bookZ,bookZ]
  · intro i ih; rw [bookS,bookS,ih,w.stake_eq a]

theorem stake_split (u : Agree x y n) (v : Agree x z n) (r : ¬ Has y n) (s : Has z n)
    (b j : N M) :
    plus (w.stake y (S n) b j) (w.stake z (S n) b j) = twice (w.stake x n b j) := by
  rw [stakeS,stakeS,← w.stake_eq u,← w.stake_eq v]
  unfold change wins
  by_cases a : w.used j n <;> by_cases e : Has w.bits (cp j n) <;> simp [a,e,r,s,twice]

theorem book_split (u : Agree x y n) (v : Agree x z n) (r : ¬ Has y n) (s : Has z n)
    (b m : N M) :
    plus (w.book y (S n) b m) (w.book z (S n) b m) = twice (w.book x n b m) := by
  apply D.ind (r:=fun m =>
    plus (w.book y (S n) b m) (w.book z (S n) b m) = twice (w.book x n b m)) _ _ _ m
  · unfold twice; funds
  · rw [bookZ,bookZ,bookZ]; rfl
  · intro i ih
    rw [bookS,bookS,bookS,tw_add,ih,w.stake_split u v r s]
    exact tw_add _ _ _ _

theorem wins_mono (h : ∀ i, w.used j i → w.wins j x i) (b : N M)
    (u : m ≤ n) : w.stake x m b j ≤ w.stake x n b j := by
  apply D.ind (r:=fun n => m ≤ n → w.stake x m b j ≤ w.stake x n b j) _ _ _ n u
  · funds
  · rintro (rfl|p)
    · exact refl _
    · exact (lt0 _ p).elim
  · intro i ih a
    rcases a with rfl|v
    · exact refl _
    apply ll (ih (ltS.mp v))
    rw [stakeS,change]
    split
    next t => rw [ite_eq_left (h i t)]; exact leP _ _
    next => exact refl _
end Watch
end IU225.Avoid
