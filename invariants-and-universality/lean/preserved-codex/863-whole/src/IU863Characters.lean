import IU863Budgets
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


abbrev negbit (s a : Real M) (i : N M) := bit s i = 1 ∧ bit a i = 1
def paritySum (s a : Real M) := iter (0 : N M)
  (fun i v => if negbit s a i then (if v = 0 then 1 else 0) else v)
def chi (m : N M) (s a : Real M) : Z M := if paritySum s a m = 0 then 1 else -1

theorem parityD (d : Num A i) (p : RV A x) (q : RV A y) :
    Num A (fun t => paritySum (x t) (y t) (i t)) := by
  apply Num.iter (s:=fun t i v => if negbit (x t) (y t) i then (if v = 0 then 1 else 0) else v)
    (Num.const _) d
  unfold negbit
  let n := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact Num.cond (((bitD p.up.up n).eq (Num.const _)).and ((bitD q.up.up n).eq (Num.const _)))
    (Num.cond (w.eq (Num.const _)) (Num.const _) (Num.const _)) w

theorem chiD (d : Num A i) (p : RV A x) (q : RV A y) :
    ZV A (fun t => chi (i t) (x t) (y t)) :=
  ZV.cond ((parityD d p q).eq (Num.const _)) (.const _) (.const _)
theorem chiR (m : N M) (s : Real M) : ZR (chi m s) :=
  fun _ _ _ p => chiD (Num.const _) (RV.const _) p
theorem parity_step (s a : Real M) :
    Step (fun i v => if negbit s a i then (if v = 0 then 1 else 0) else v) := by
  intro Γ A i j d v; unfold negbit; jl

variable {s t a b : Real M}
theorem chi0 (s a : Real M) : chi 0 s a = 1 := by
  rw [chi,paritySum,iter_zero _ (parity_step s a),ite_eq_left rfl]
theorem chiS (m : N M) (s a : Real M) :
    chi (S m) s a = if negbit s a m then -chi m s a else chi m s a := by
  unfold chi paritySum; rw [iter_succ _ (parity_step s a)]
  split
  · split <;> simp only [nz,↓reduceIte] <;> grind
  rfl

syntax "wc1" : tactic
macro_rules
  | `(tactic| wc1) => `(tactic| first
    | with_reducible apply chiD | with_reducible apply sampleD
    | with_reducible apply twistD | ws1)
macro "wc" : tactic => `(tactic| repeat' wc1)

theorem chi_comm (m : N M) (s a : Real M) : chi m s a = chi m a s := by
  apply D.ind (r:=fun n => chi n s a = chi n a s) _ _ _ m
  · wc
  · rw [chi0,chi0]
  intro n h; rw [chiS,chiS,h]
  split <;> split <;> unfold negbit at * <;> grind

theorem chi_sq (m : N M) (s a : Real M) : chi m s a * chi m s a = 1 := by
  unfold chi; split <;> grind

theorem chi_flat (m : N M) (s : Real M) : Flat m (chi m s) := by
  intro a b t
  apply D.ind (r:=fun n => Agree a b n → chi n s a = chi n s b) _ _ _ m t
  · wc
  · intro _; rw [chi0,chi0]
  intro n h e; rw [chiS,chiS,h (e.mono (.inr (next _)))]
  have u : negbit s a n = negbit s b n := by unfold negbit; rw [e n (next _)]
  split <;> split <;> grind

def Empty (m : N M) (s : Real M) := ∀ i, i < m → bit s i = 0
theorem emptyD (d : Num A i) (p : RV A x) : D A (fun t => Empty (i t) (x t)) := by
  apply D.allN
  let z := Num.norm (V.last A)
  exact (z.lt d.up).imp ((bitD p.up z).eq (Num.const _))

theorem chi_empty (e : Empty m s) (a : Real M) : chi m s a = 1 := by
  apply D.ind (r:=fun n => Empty n s → chi n s a = 1) _ _ _ m e
  · repeat' first | with_reducible apply emptyD | wc1
  · intro _; exact chi0 _ _
  intro i h u
  rw [chiS,ite_eq_right (fun w => nz (w.1.symm.trans (u _ (next _))))]
  exact h (fun _ t => u _ (IU823FO.trans t (next _)))
end IU863.Labels.Walsh
end
