import IU882Transfer
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}

/-- The auxiliary state space has two sorts. For either fixed sort s we
rotate triples consisting of an opposite-sort symbol and its two lifts
of sort s. Other symbols are fixed. -/
def opp (s : N M) := if s = 0 then (1 : N M) else 0
def lift (j t : N M) := S (cp j t)
def turn (s x : N M) :=
  let t := hi x
  let k := lo (pred t)
  let r := hi (pred t)
  if lo x = opp s then cp s (lift 0 t)
  else if lo x = s then
    if t = 0 then x
    else if k = 0 then cp s (lift 1 r)
    else if k = 1 then cp (opp s) r
    else x
  else x

theorem opp_ne (s : N M) : s ≠ opp s := by
  unfold opp
  split
  next h => rw [h]; exact Ne.symm nz
  next h => exact h

theorem rotA (s t : N M) : turn s (cp (opp s) t) = cp s (lift 0 t) := by
  simp only [turn,lo_cp,hi_cp,ite_true]
theorem rotB (s t : N M) : turn s (cp s (lift 0 t)) = cp s (lift 1 t) := by
  simp only [turn,lo_cp,hi_cp,ite_eq_right (opp_ne s),ite_true,lift,sn,ite_false,pred_s]
theorem rotC (s t : N M) : turn s (cp s (lift 1 t)) = cp (opp s) t := by
  simp only [turn,lo_cp,hi_cp,ite_eq_right (opp_ne s),ite_true,lift,sn,ite_false,pred_s,
    ite_eq_right nz]

theorem rot3 (s x : N M) : turn s (turn s (turn s x)) = x := by
  rw [← split_all x]
  generalize lo x = i
  generalize hi x = t
  by_cases a : i = opp s
  · subst i; rw [rotA,rotB,rotC]
  by_cases b : i = s
  · subst i
    rcases casesN t with rfl|⟨u,rfl⟩
    · simp only [turn,lo_cp,hi_cp,ite_eq_right a,ite_true]
    · rw [← split_all u]
      generalize lo u = j
      generalize hi u = k
      by_cases t : j = 0
      · subst j
        change turn s (turn s (turn s (cp s (lift 0 k)))) = _
        rw [rotB,rotC,rotA]
        rfl
      by_cases v : j = 1
      · subst j
        change turn s (turn s (turn s (cp s (lift 1 k)))) = _
        rw [rotC,rotA,rotB]
        rfl
      simp only [turn,lo_cp,hi_cp,ite_eq_right a,ite_true,sn,ite_false,pred_s,
        ite_eq_right t,ite_eq_right v]
  · simp only [turn,lo_cp,hi_cp,ite_eq_right a,ite_eq_right b]

theorem turn_inj {s v w : N M} (e : turn s v = turn s w) : v = w := by
  rw [← rot3 s v,← rot3 s w,e]

theorem ceq (h : Computes o x) (k : Computes o y) (l : Computes o z) (m : Computes o w) :
    Computes o (fun i => if x i = y i then z i else w i) := by
  apply (h.iflt k m (k.iflt h m l)).cong
  intro i
  rcases total (x i) (y i) with t|t
  · rcases t with t|t
    · simp [t,ir]
    · simp [t,ne_of_lt t]
  · simp [t,nlt (le_of_lt t),Ne.symm (ne_of_lt t)]

theorem cOpp (u : Computes o x) : Computes o (fun i => opp (x i)) :=
  u.ifz (Computes.kon _) (Computes.kon _)

theorem cTurn (a : Computes o x) (b : Computes o y) :
    Computes o (fun i => turn (x i) (y i)) := by
  have j := b.right.prev.left
  have k := b.right.prev.right
  have r := cOpp a
  open Computes in
    exact ceq b.left r (a.pair ((kon 0).pair b.right).succ)
      (ceq b.left a (b.right.ifz b (j.ifz (a.pair ((kon 1).pair k).succ)
        (ceq j (kon 1) (r.pair k) b))) b)
end IU882.Ray
