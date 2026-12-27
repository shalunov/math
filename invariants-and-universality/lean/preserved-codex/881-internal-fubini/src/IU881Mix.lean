import IU881Erase
/-! Initial blocks of rows indexed by arbitrary naturals of M. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def block (n k : N M) := if lo k < n then S (ev k) else ev k
def mix (n : N M) (x y : Real M) := selectBits (block n) (join x y)

theorem block_in (n : N M) : Inside (block n) :=
  graph_exists (by unfold block ev; fd)

theorem mixV (h : Num A i) (u : RV A r) (v : RV A s) :
    RV A (fun t => mix (i t) (r t) (s t)) := by
  apply FnV.tape
  have j := Num.norm (V.last A)
  exact (joinV u v).up.bit.call (Num.cond (j.lo.lt h.up) (j.add j).s (j.add j))

theorem row_mix (n : N M) (x y : Real M) (i : N M) :
    row M (mix n x y) i = if i < n then row M y i else row M x i := by
  have t (z : Real M) (k) : bit (row M z i) k = bit z (cp i k) := by
    unfold bit; rw [row_spec]
  split
  next h =>
    apply Real.by_bit; intro k
    rw [t,t,mix,select_bit (block_in _),block,lo_cp,ite_eq_left h]
    exact (join_spec _ _ _).2
  next h =>
    apply Real.by_bit; intro k
    rw [t,t,mix,select_bit (block_in _),block,lo_cp,ite_eq_right h]
    exact (join_spec _ _ _).1

theorem mix_succ (I a H : M.obj) (n : N M) (x y z : Real M) :
    value M I a H (mix (S n) x (splice n y z)) =
    value M I a H (mix n (splice n x z) y) := by
  apply by_rows; intro i
  rw [row_mix,row_mix]
  by_cases h : i = n
  · subst i; rw [ite_eq_left (next n),ite_eq_right (ir n),splice_row,splice_row]
  rw [splice_other h,splice_other h]
  have u : i < S n ↔ i < n := ltS.trans (or_iff_right h)
  simp only [u]

def retained (I a H : M.obj) (n : N M) (x y : Real M) :=
  value M I a H (mix n x y) = value M I a H x

theorem retainedD (I a H : M.obj) (t : Num A i) (u : RV A r) (v : RV A s) :
    D A (fun z => retained I a H (i z) (r z) (s z)) :=
  (outputD _ _ _ (mixV t u v)).eq (outputD _ _ _ u)

def unchanged (I a H : M.obj) (n : N M) :=
  Fair M fun x => Fair M (retained I a H n x)

theorem unchanged_zero (I a H : M.obj) : unchanged (M:=M) I a H 0 := by
  apply (fair_true M).mono; intro x _
  apply (fair_true M).mono; intro y _
  apply by_rows
  intro i; rw [row_mix,ite_eq_right (lt0 i)]

theorem unchanged_step (ad : AD M) (e : erase I a H n) (h : unchanged I a H n) :
    unchanged I a H (S n) := by
  have d : binaryD (retained (M:=M) I a H n) := retainedD I a H (Num.const n)
  have t := (resampling ad n (p:=fun z => Fair M (retained I a H n z))
    (fun u => conditionalD d u)).mpr h
  apply (t.inter e).mono; intro x hx
  apply (resampling ad n (p:=retained I a H (S n) x)
    (fun y => retainedD I a H (Num.const _) (RV.const x) y)).mp
  apply (interchange ad (p:=fun z y => retained I a H (S n) x (splice n y z))
    (fun z y => retainedD I a H (Num.const _) (RV.const x) (spliceV n y z))).mp
  apply (hx.1.inter hx.2).mono; intro z hz
  apply hz.1.mono; intro y hy
  exact (mix_succ I a H n x y z).trans (hy.trans hz.2)

end IU881.Freeze
