module
public import RegularFibreSize14
public import PfaffPairGeneric14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns
variable {I J:Type}
def velocity (e:Bool) (a b:Poly 2) (z:Space 2) :=
  eval z (pderiv 1 b)-(if e then Real.exp (eval z a) else 1/(1+(eval z a)^2))*eval z (pderiv 1 a)
def envelope (e:Bool) (a b:Poly 2) (z:Space 2) : Space 2 :=
  ![residualFn e a b z-z 1*velocity e a b z, velocity e a b z]
theorem velocity_smooth (e:Bool) (a b:Poly 2) : ContDiff ℝ 1 (velocity e a b) := by
  cases e
  · exact (eval_smooth _).sub ((contDiff_const.div (contDiff_const.add ((eval_smooth a).pow 2))
      (fun z=>by positivity)).mul (eval_smooth _))
  exact (eval_smooth _).sub ((Real.contDiff_exp.comp (eval_smooth _)).mul (eval_smooth _))
theorem envelope_smooth (e:Bool) (a b:Poly 2) : ContDiff ℝ 1 (envelope e a b) := by
  apply contDiff_pi.mpr;intro i;fin_cases i
  · exact (residual_smooth e a b).sub ((contDiff_apply ℝ (fun _ : Fin 2=>ℝ) 1).mul (velocity_smooth e a b))
  exact velocity_smooth e a b
theorem vertical_poly (p:Poly 2) (x t:ℝ) :
    HasDerivAt (fun w:ℝ=>eval ![x,w] p) (eval ![x,t] (pderiv 1 p)) t := by
  have h : HasDerivAt (fun w:ℝ=>(![x,w]:Space 2)) ![0,1] t := by
    apply hasDerivAt_pi.mpr;intro i;fin_cases i
    · exact hasDerivAt_const t x
    exact hasDerivAt_id' t
  simpa [pairing,Fin.sum_univ_two] using poly_deriv p h
theorem velocity_deriv (e:Bool) (a b:Poly 2) (x t:ℝ) :
    HasDerivAt (fun w:ℝ=>residualFn e a b ![x,w]) (velocity e a b ![x,t]) t := by
  cases e
  · exact (vertical_poly b x t).sub ((Real.hasDerivAt_arctan _).comp t (vertical_poly a x t))
  exact (vertical_poly b x t).sub ((Real.hasDerivAt_exp _).comp t (vertical_poly a x t))
def ep (e:Bool) (a b:ParamPoly I 2) (q:I→ℝ) := envelope e (specialise q a) (specialise q b)
def slopeSet (e:Bool) (a b:ParamPoly I 2) (d:I⊕Fin 2→ℝ) :=
  let q:= d∘Sum.inl
  let h:=d∘Sum.inr
  {z:Space 2 | let A:=readPoly a q z;let B:=readPoly b q z;let At:=readPoly (pderiv 1 a) q z
               let Bt:=readPoly (pderiv 1 b) q z;let arg:=B-(h 0+h 1*z 1)
               if e then Bt-arg*At=h 1 else (Bt-h 1)*(1+A^2)=At}
theorem slope_fmt (e:Bool) (a b:ParamPoly I 2) : Format false (slopeSet e a b) := by
  apply format_of;intro α U x z hx hz
  have q:V false U (fun p=>x p∘Sum.inl) := fun i=>hx (.inl i)
  have shift:=Ruled.add_term (hx (.inr 0)) (Ruled.mul_term (hx (.inr 1)) (hz 1))
  cases e
  · exact Uniform.eq (Ruled.mul_term (Uniform.sub (read_term (pderiv 1 b) q hz) (hx (.inr 1)))
      (Ruled.add_term (Uniform.c 1) (by simpa only [sq] using Ruled.mul_term (read_term a q hz) (read_term a q hz)))) (read_term (pderiv 1 a) q hz)
  exact Uniform.eq (Uniform.sub (read_term (pderiv 1 b) q hz) (Ruled.mul_term (Uniform.sub (read_term b q hz) shift) (read_term (pderiv 1 a) q hz))) (hx (.inr 1))
theorem envelope_cover [Fintype I] (e:Bool) (a b:ParamPoly I 2) : ∃K,∀q h,PieceCover K {z|ep e a b q z=h} := by
  let X (d:I⊕Fin 2→ℝ) z := readPoly a (d∘Sum.inl) z
  let Y (d:I⊕Fin 2→ℝ) (z:Space 2) := readPoly b (d∘Sum.inl) z-(d (.inr 0)+d (.inr 1)*z 1)
  have hX : SliceGraph false X := fun hq hw ht=>Uniform.eq (read_term a (fun i=>hq (.inl i)) hw) ht
  have hY : SliceGraph false Y := fun hq hw ht=>Uniform.eq (Uniform.sub (read_term b (fun i=>hq (.inl i)) hw)
    (Ruled.add_term (hq (.inr 0)) (Ruled.mul_term (hq (.inr 1)) (hw 1)))) ht
  obtain ⟨K,H⟩:=one_leaf_pieces e (slope_fmt e a b) hX hY
  refine ⟨K,fun q h=>?_⟩
  convert! H (Sum.elim q h) using 1
  ext z
  let A:=eval z (specialise q a);let B:=eval z (specialise q b)
  let C:=eval z (pderiv 1 (specialise q a));let D:=eval z (pderiv 1 (specialise q b))
  have hA : 0<1+A^2 := by positivity
  have eta (g:Space 2) : g= h ↔ g 0=h 0 ∧ g 1=h 1 := by
    refine ⟨fun he=>⟨congrFun he 0,congrFun he 1⟩,?_⟩
    rintro ⟨h0,h1⟩;funext i;fin_cases i <;> assumption
  change ep e a b q z=h ↔ _
  rw [eta]
  cases e <;> simp only [ep,envelope,velocity,residualFn,value,X,Y,slopeSet,readPoly,specialise,←pderiv_map,Set.mem_setOf_eq,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_fin_one,Sum.elim_comp_inl,Sum.elim_comp_inr,Function.comp_apply,Sum.elim_inr,Bool.false_eq_true,ite_false,ite_true]
  · change (B-Real.arctan A-z 1*(D-1/(1+A^2)*C)=h 0 ∧ D-1/(1+A^2)*C=h 1) ↔
      (D-h 1)*(1+A^2)=C ∧ B-(h 0+h 1*z 1)=Real.arctan A
    have slope : D-1/(1+A^2)*C=h 1 ↔ (D-h 1)*(1+A^2)=C := by
      rw [show 1/(1+A^2)*C=C/(1+A^2) by ring,←eq_div_iff hA.ne']
      constructor <;> intro hh <;> linarith only [hh]
    constructor
    · rintro ⟨p,r⟩;rw [r] at p;exact ⟨slope.mp r,by linarith only [p,mul_comm (z 1) (h 1)]⟩
    rintro ⟨r,p⟩;have rr:=slope.mpr r;rw [rr];exact ⟨by linarith only [p,mul_comm (z 1) (h 1)],rfl⟩
  change (B-Real.exp A-z 1*(D-Real.exp A*C)=h 0 ∧ D-Real.exp A*C=h 1) ↔
      D-(B-(h 0+h 1*z 1))*C=h 1 ∧ B-(h 0+h 1*z 1)=Real.exp A
  constructor
  · rintro ⟨p,r⟩;rw [r] at p
    have eq : B-(h 0+h 1*z 1)=Real.exp A := by linarith only [p,mul_comm (z 1) (h 1)]
    exact ⟨eq.symm ▸ r,eq⟩
  rintro ⟨r,p⟩;rw [p] at r;rw [r];exact ⟨by linarith only [p,mul_comm (z 1) (h 1)],rfl⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
