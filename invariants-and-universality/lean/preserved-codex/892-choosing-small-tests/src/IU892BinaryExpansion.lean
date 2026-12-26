import IU892Interval
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU823FO IU821FO Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
def high (r : M.obj) (n a : N M) : Prop :=
  M.atPair r (S (plus a a)).v (pow (S n)).v
def halve (r : M.obj) (n a : N M) : N M :=
  if high r n a then S (plus a a) else plus a a
def rank (r : M.obj) := iter (M:=M) 0 (halve r)
def digit (r : M.obj) (n : N M) : N M :=
  if high r n (rank r n) then 1 else 0
def expand (r : M.obj) : Real M := tape (digit r)

variable {r : Γ → M.obj} {n a : Γ → N M}
theorem highD (hr : V A r) (hn : Num A n) (ha : Num A a) :
    D A (fun t => high (r t) (n t) (a t)) :=
  ((ha.add ha).s.v.ord (stretchD (Num.const 1) hn.s).v).mem hr
theorem halveD (hr : V A r) (hn : Num A n) (ha : Num A a) :
    Num A (fun t => halve (r t) (n t) (a t)) :=
  Num.cond (highD hr hn ha) (ha.add ha).s (ha.add ha)
theorem rankD (hr : V A r) (hn : Num A n) : Num A (fun t => rank (r t) (n t)) :=
  Num.iter (s:=fun t => halve (r t)) (Num.const 0) hn
    (halveD hr.up.up (Num.norm (V.last A).up) (Num.norm (V.last _)))
theorem digitD (hr : V A r) : FnV A (fun t => digit (M:=M) (r t)) := by
  let i := Num.norm (V.last A)
  exact Num.cond (highD hr.up i (rankD hr.up i)) (Num.const 1) (Num.const 0)

variable (r₀ : M.obj)
theorem halve_step : Step (M:=M) (halve r₀) :=
  fun n a => halveD (V.const r₀) n a
theorem rank_zero : rank (M:=M) r₀ 0 = 0 := iter_zero _ (halve_step r₀)
theorem rank_s (i : N M) : rank r₀ (S i) = halve r₀ i (rank r₀ i) :=
  iter_succ _ (halve_step r₀) i
theorem expand_bit (i : N M) : bit (expand r₀) i = digit r₀ i := by
  have h := (digitD (A:=base M) (V.const r₀)).internal M.empty
  rw [expand, Inside.bit_tape (show Inside (M:=M) (digit r₀) from h)]
  unfold digit
  split <;> simp

theorem rank_read (i : N M) :
    rank r₀ (S i) = plus (plus (rank r₀ i) (rank r₀ i)) (bit (expand r₀) i) := by
  rw [rank_s,expand_bit]
  unfold digit halve
  split
  · exact ((ps _ 0).trans (congrArg S (p0 _))).symm
  exact (p0 _).symm

theorem rank_agree {r s : M.obj} {i : N M} (h : Agree (expand r) (expand s) i) :
    rank r i = rank s i := by
  refine D.ind (r:=fun n : N M => Agree (expand r) (expand s) n → rank r n = rank s n)
    ?_ ?_ ?_ i h
  · apply D.imp
    · exact agreeD (RV.const (expand r)) (RV.const (expand s)) (Num.norm (V.root M))
    exact (rankD (V.const r) (Num.norm (V.root M))).eq (rankD (V.const s) (Num.norm (V.root M)))
  · intro _; rw [rank_zero,rank_zero]
  · intro n ih ag
    have t := ih (fun j hj => ag j (trans hj (next n)))
    rw [rank_read,rank_read,t,ag n (next n)]

#print axioms rank_agree
end IU892Transfer
