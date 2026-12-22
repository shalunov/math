module
public import WeightedDefectiveBinomial15
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Weighted15

def direction (z:ℂ):ℂ:=z/(‖z‖:ℂ)

theorem finite_power_fibre (b:ℕ) (bp:0<b) (v:ℂ) : Set.Finite {z:ℂ|z^b=v} := by
  let p:ℂ[X]:=X^b-C v
  have nz:p≠0:=by
    intro h
    have e:=congrArg (fun q:ℂ[X]=>q.coeff b) h
    simp [p,Polynomial.coeff_C,bp.ne',Ne.symm bp.ne'] at e
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro z h
  change eval z p=0
  simp [p,(show z^b=v from h)]

theorem direction_unit (x:ℂ) (ne:x≠0):‖direction x‖=1:=by
  simp [direction,norm_div,ne]

/-- A deficient pair with the second projected coordinate real has only
finitely many first-coordinate phases. In particular away from the
discarded wall no phase can creep towards the real axis. -/
theorem finite_defective_phases (a b:ℕ) (bp:0<b) (c:ℂ) (cn:c≠0) :
    ∃T:Set ℂ,T.Finite ∧ ∀x y:ℂ, x≠0 → y.im=0 → y^a=c*x^b → direction x∈T := by
  let v:ℂ:=(‖c‖:ℂ)/c
  refine ⟨{u:ℂ|u^b=v}∪{u:ℂ|u^b= -v},(finite_power_fibre b bp v).union (finite_power_fibre b bp (-v)),?_⟩
  intro x y xn real eq
  let q:ℝ:=y.re^a/‖x‖^b
  have yr:(y.re:ℂ)=y:=Complex.ext rfl (by simp [real])
  have e:c*direction x^b=(q:ℂ):=by
    simp only [direction,div_pow,mul_div_assoc',q,Complex.ofReal_div,Complex.ofReal_pow,yr,eq]
  have n:|q|=‖c‖:=by
    have e':=congrArg norm e
    simpa [norm_mul,norm_pow,direction_unit x xn,Complex.norm_real] using e'.symm
  have one {u:ℂ} (h:c*direction x^b=u):direction x^b=u/c:=
    (eq_div_iff cn).mpr ((mul_comm ..).trans h)
  rcases le_total 0 q with pos|neg
  · left
    rw [abs_of_nonneg pos] at n
    exact one (e.trans (congrArg Complex.ofReal n))
  · right
    rw [abs_of_nonpos neg] at n
    have h:q= -‖c‖:=by linarith
    simpa [v,neg_div] using one (e.trans (congrArg Complex.ofReal h))

theorem phase_lower (T:Set ℂ) (fin:T.Finite) :
    ∃δ:ℝ,0<δ ∧ ∀u∈T,u.im≠0 → δ≤|u.im| := by
  classical
  induction T,fin using Set.Finite.induction_on with
  | empty=>exact ⟨1,one_pos,by simp⟩
  | @insert u T notin ft ih=>
    obtain ⟨δ,pos,all⟩:=ih
    by_cases z:u.im=0
    · exact ⟨δ,pos,fun v hv nv=>all v ((Set.mem_insert_iff.mp hv).resolve_left (fun e=>nv (e ▸ z))) nv⟩
    refine ⟨min δ |u.im|,lt_min pos (abs_pos.mpr z),?_⟩
    intro v hv vn
    rcases Set.mem_insert_iff.mp hv with rfl|h
    · exact min_le_right .. 
    · exact (min_le_left ..).trans (all _ h vn)

theorem defective_angle_gap (a b:ℕ) (bp:0<b) (c:ℂ) (cn:c≠0) :
    ∃δ:ℝ,0<δ ∧ ∀x y:ℂ,x.im≠0 → y.im=0 → y^a=c*x^b → δ*‖x‖≤|x.im| := by
  obtain ⟨T,fin,all⟩:=finite_defective_phases a b bp c cn
  obtain ⟨δ,pos,lo⟩:=phase_lower T fin
  refine ⟨δ,pos,fun x y nx real eq=>?_⟩
  have xn:x≠0:=fun e=>nx (by simp [e])
  have pn:0<‖x‖:=norm_pos_iff.mpr xn
  have di:(direction x).im=x.im/‖x‖:=Complex.div_ofReal_im ..
  have h:=lo (direction x) (all x y xn real eq) (di ▸ div_ne_zero nx pn.ne')
  rwa [di,abs_div,abs_of_pos pn,le_div_iff₀ pn] at h
end EAC.ResultI.Weighted15
end
