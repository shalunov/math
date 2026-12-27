import ChartProbability874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

variable {E D P K O a μ : B.obj}
open IU862.Native.Bridge IU822Internal.DiagProb
open IU.SmallTests.DMeasure
variable {s v r : B.obj}


open IU892Transfer (native)
local notation "RZ" => native (sm_zf z) (sm_omega z)
open IU862.Native.Iteration.Raw
open IU821FO (Cyl stretch pow)
open IU892Transfer (bits)
variable {b t : B.obj}


def wt (j i : N B) := if i = 0 then B.empty else RationalCut B (qRead B (cp i (pow j)).v)

theorem dwt {i : Γ → N B} (j : N B) (d : Num A i) : V A (fun t => wt j (i t)) :=
  V.ite (d.eq (Num.const 0)) (V.const _)
    (vRationalCutRead (d.cp (Num.const (pow j))).v)

theorem wt_zero (j : N B) : wt j 0 = B.empty := by simp [wt]
theorem wt_pos (j : N B) (h : 0 < i) :
    wt j i = RationalCut B ⟨i,pow j,h,IU821FO.pow_pos j⟩ := by
  let q : QPos B := ⟨i,pow j,h,IU821FO.pow_pos j⟩
  unfold wt
  simp only [(ne_of_lt h).symm,ite_false]
  exact congrArg (RationalCut B) (qRead_code q)

theorem wt_succ (j i : N B) :
    CutAdd B (wt j i) (wt j 1) = wt j (S i) := by
  rcases zle i with rfl|h
  · rw [wt_zero,wt_pos (i:=1) j (next 0),cutAdd_comm (numerical_zero _) (rationalCut_mem _),
      cut_add_zero (rationalCut_mem _)]
    exact (wt_pos (i:=1) j (next 0)).symm
  · rw [wt_pos j h,wt_pos (i:=1) j (next 0),wt_pos j (llt (zle _) (next _)),cut_add_rational]
    apply rationalCut_congr
    change times (plus (times i (pow j)) (times 1 (pow j))) (pow j) =
      times (S i) (times (pow j) (pow j))
    rw [IU862.Native.Arithmetic.one_mul,← succ_mul,IU862.Native.Arithmetic.mul_assoc]

theorem wt_mark (j i x y : N B) (hy : 0 < y) :
    marked (wt j i) x y ↔ times x (pow j) < times i y := by
  rcases zle i with rfl|h
  · rw [wt_zero,IU862.Native.Arithmetic.zero_mul]
    unfold marked
    rw [liftCut_empty]
    exact iff_of_false (B.empty_spec _) (lt0 _)
  · let q : QPos B := ⟨i,pow j,h,IU821FO.pow_pos j⟩
    rw [wt_pos j h]
    rcases zle x with rfl|hx
    · rw [marked_iff (rationalCut_mem q),IU862.Native.Arithmetic.zero_mul]
      have hh := q_half_lt q
      exact iff_of_true ⟨hy,qHalf q,(rationalCut_has q _).mpr hh,by
        rw [IU862.Native.Arithmetic.zero_mul]
        exact mul_pos (qHalf q).num_pos hy⟩ (mul_pos h hy)
    · let p : QPos B := ⟨x,y,hx,hy⟩
      exact (marked_pos (rationalCut_mem q) p).trans (rationalCut_has q p)

theorem stretch_eq (i n : N B) : stretch i n = times i (pow n) := by
  apply D.ind (r:=fun j => stretch i j = times i (pow j)) _ _ _ n
  · have d := Num.norm (V.root B)
    exact (IU821FO.stretchD (Num.const i) d).eq
      (numTimes (Num.const i) (IU821FO.stretchD (Num.const 1) d))
  · rw [pow,IU821FO.stretch_zero,IU821FO.stretch_zero,IU862.Native.Arithmetic.mul_one]
  · intro j h
    rw [IU821FO.stretch_s,h,pow,pow,IU821FO.stretch_s,IU862.Native.Arithmetic.mul_add]

#print axioms dwt
#print axioms wt_succ
#print axioms wt_mark
#print axioms stretch_eq
end IU874.Link
