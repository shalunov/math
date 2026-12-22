module
public import OrdinaryPhysicalBand16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Normal14 Toric16.General16
variable {d n e:ℕ} {I:Type*} {W:Set (Point n)} {B:Rows d n}
def reading {P:Fin d→BP n} {S:Set (Vec n)} (h:Weighted15.RootChart S P) (a:Fin n→ℕ) (v:Vec d) (u:ℂ):ℝ:=
  let p:=spec (observant h a) v
  Real.log ‖p.eval u/p.coeff h.m.natDegree‖

theorem safe_reading {l:Filter I} (m:Model W e) (pos:∀i j,0<B i j) (ih:Fin d)
    (h:Weighted15.RootChart (chart0 W) (plain B)) (C:ℝ)(cp:0<C)
    (proper:∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖))
    (w:WeightCone d) (gen:w∈genericRates d) (a:Fin n→ℕ) (s:ℝ)
    (avoid:∀z∈Trop W,realRows B z=w→probe a z≠s)
    (b:I→ℝ) (bp:∀t,0<b t)(small:Tendsto b l (𝓝 0)) (v:I→Vec d) (vt:∀t,Torus (v t))
    (base:∀t,b t • logvec (v t)=w) (u:I→ℂ) (rad:∀t,‖u t‖=Real.exp (s/b t)):
    Tendsto (fun t=>b t*reading h a (v t) (u t)) l (𝓝 (profile h a w s)):=by
  let P:=observant h a
  let q:=fun t=>spec P (v t)
  let U:=fun t=>b t*(Real.log (height (q t) ‖u t‖)-Real.log ‖(q t).coeff h.m.natDegree‖)
  have bl:Tendsto (fun t=>b t • logvec (v t)) l (𝓝 w):=by simpa only [base] using (tendsto_const_nhds : Tendsto (fun _:I=>w) l (𝓝 w))
  have good:=log_evaluation v vt b bp small w gen bl h.D h.nz
  have lc:=active_coefficient h a
  have pn:P≠0:=by intro zero;apply lc;change P.coeff _=0;rw [zero,coeff_zero]
  have ct:=coefficient_transform v vt b bp small w gen bl P pn s
  have lt:=log_evaluation v vt b bp small w gen bl (P.coeff h.m.natDegree) lc
  have val:Tendsto U l (𝓝 (profile h a w s)):=by
    simpa only [U,q,profile,rad,mul_sub,spec,coeff_map,P] using ct.sub lt.1
  obtain ⟨δ,dp,gap⟩:=compact_gap m.closed C cp proper {w} isCompact_singleton a s avoid
  obtain ⟨K,k1,comp⟩:=test_radius h.m.natDegree
  let E:=fun t=>b t*reading h a (v t) (u t)-U t
  have cut:∀ᶠt in l,‖E t‖≤b t*Real.log K:=by
    have tiny:Tendsto (fun t=>b t*Real.log 2) l (𝓝 0):=by simpa using small.mul_const (Real.log 2)
    filter_upwards [good.2,small.eventually_lt_const dp,tiny.eventually_lt_const dp] with t dok bd bm
    obtain ⟨Y,yi,yr,hf⟩:=observed_fibre h (v t) dok
    obtain ⟨lead,ln,fac⟩:=hf a
    let Z:=fun i=>observed a (Y i)
    have ur:0<‖u t‖:=(rad t) ▸ Real.exp_pos _
    have us:b t*Real.log ‖u t‖=s:=by rw [rad,Real.log_exp];field_simp [(bp t).ne']
    have sep (i):separated (u t) (Z i):=by
      obtain ⟨p,pw,py,pv⟩:=true_member m pos ih h _ (vt _) Y ⟨yi,yr,hf⟩ i
      have rz:observed a p.2≠0:=by rw [observed_chi];exact mon_torus (fun _:Fin 1=>fun i=>(a i:ℤ)) (m.closed.1 _ pw) 0
      change separated _ (observed a (Y i));rw [←py]
      exact gap_implies_separated (bp t) bm _ _ (norm_pos_iff.mp ur) rz us (gap _ (bp _) bd p pw (pv ▸ base t))
    have hv:=comp Z (u t) (norm_pos_iff.mp ur) sep
    have h0:0<height (bankPoly Z) ‖u t‖:=bank_height_pos Z _ ur
    change |b t*Real.log ‖(q t).eval (u t)/(q t).coeff _‖-b t*(Real.log (height (q t) ‖u t‖)-Real.log ‖(q t).coeff _‖)|≤_
    change q t=Polynomial.C lead*bankPoly Z at fac
    rw [fac,coeff_C_mul,bank_full,mul_one,eval_mul,eval_C,mul_div_cancel_left₀ _ ln,height_scale _ _ _ ur,Real.log_mul (norm_ne_zero_iff.mpr ln) h0.ne',add_sub_cancel_left,←mul_sub,abs_mul,abs_of_pos (bp _)]
    exact mul_le_mul_of_nonneg_left hv (bp t).le
  have ez:Tendsto E l (𝓝 0):=squeeze_zero_norm' cut (by simpa using small.mul_const (Real.log K))
  simpa only [E,sub_add_cancel,zero_add] using ez.add val
end EAC.ResultI.StrictCone.Newton16
end
