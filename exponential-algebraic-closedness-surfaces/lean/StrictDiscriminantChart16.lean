module
public import StrictSplitDifferences16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

def adjusted (s:ℝ) (m:ℕ) (z:Vec d):Vec d:=(s:ℂ) • powers m z

theorem adjusted_an (s:ℝ) (m:ℕ) (z:Vec d):AnalyticAt ℂ (adjusted s m) z:=
  (scale_an _ _).comp (powers_an _ _)
theorem adjusted_zero (s:ℝ) {m:ℕ} (hm:0<m):adjusted s m (0:Vec d)=0:=by
  ext i;simp [adjusted,powers,hm.ne']

/-- A single polynomial certificate suffices for simultaneous holomorphic
factorization with monomial differences. The output polynomial identity is
valid on every boundary fibre, including crossing points, with multiplicity. -/
theorem bezout_chart (P:Eqn d) (mon:P.Monic) (L:BP d) (U V:Eqn d) (bez:U*P+V*P.derivative=C L):
    ∀b:Vec d→Vec d,AnalyticAt ℂ b 0→IsMonomial (fun z=>MvPolynomial.eval (b z) L)→
      ∃s:ℝ,0<s ∧ ∃m:ℕ,0<m ∧ ∃g:Fin P.natDegree→Vec d→ℂ,
        (∀i,AnalyticOnNhd ℂ (g i) (ball 0 rad)) ∧
        (∀z∈ball (0:Vec d) rad,∀y,height P (b (adjusted s m z),y)=∏i,(y-g i z)) ∧
        (∀i j,i≠j→IsMonomial (fun z=>g i z-g j z)) := by
  intro b ab prep
  obtain ⟨s,sp,B,ct,an,norm⟩:=normalize_germ b ab _ (mon_nonzero _ prep)
  have reg (x:Vec d) (hx:x∈punctured d) (y:ℂ) (hr:(spec P (B x)).eval y=0)
      (hd:(spec P (B x)).derivative.eval y=0):False:=by
    have eq:=congrArg (fun a:Eqn d=>(spec a (B x)).eval y) bez
    simp only [spec,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,←derivative_map] at eq
    change _*(spec P (B x)).eval y+_*(spec P (B x)).derivative.eval y=MvPolynomial.eval (B x) L at eq
    rw [hr,hd,mul_zero,mul_zero,zero_add] at eq
    have e:=norm x (punctured_ball hx)
    rw [e.1] at eq
    exact e.2 (fun i=>mul_ne_zero (Complex.ofReal_ne_zero.mpr sp.ne') (hx i).2) eq.symm
  obtain ⟨m,mp,g,ag,fact⟩:=quasiordinary_sheets P mon B ct an reg
  have dec (z:Vec d) (hz:z∈ball 0 rad):∀y,height P (b (adjusted s m z),y)=∏i,(y-g i z):=by
    have q:powers m z∈ball (0:Vec d) 1:=by
      have sm:∀i,‖z i‖<rad:=(pi_norm_lt_iff (by norm_num [rad])).mp (mem_ball_zero_iff.mp hz)
      exact mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i=>by
        change ‖z i^m‖<1;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) ((sm i).trans (by norm_num [rad])) mp.ne')
    intro y;have a:=fact z hz y;rw [(norm _ q).1] at a;exact a
  refine ⟨s,sp,m,mp,g,ag,dec,?_⟩
  have ad:AnalyticAt ℂ b (adjusted s m (0:Vec d)):=by rw [adjusted_zero s mp];exact ab
  exact differences P V U L bez (fun z=>b (adjusted s m z)) (ad.comp (adjusted_an s m _))
    (mon_scale_power prep s sp m mp) g (fun i=>ag i _ (mem_ball_self (by norm_num [rad])))
    (by filter_upwards [ball_mem_nhds (0:Vec d) (show 0<rad by norm_num [rad])] with z hz;exact dec z hz)

theorem discriminant_chart (P:Eqn d) (mon:P.Monic) (ir:Irreducible P) (deg:0<P.natDegree):
    ∃L:BP d,L≠0 ∧ ∀b:Vec d→Vec d,AnalyticAt ℂ b 0→IsMonomial (fun z=>MvPolynomial.eval (b z) L)→
      ∃s:ℝ,0<s ∧ ∃m:ℕ,0<m ∧ ∃g:Fin P.natDegree→Vec d→ℂ,
        (∀i,AnalyticOnNhd ℂ (g i) (ball 0 rad)) ∧
        (∀z∈ball (0:Vec d) rad,∀y,height P (b (adjusted s m z),y)=∏i,(y-g i z)) ∧
        (∀i j,i≠j→IsMonomial (fun z=>g i z-g j z)) := by
  obtain ⟨L,live,U,V,bez⟩:=discrim P ir deg.ne'
  exact ⟨L,live,bezout_chart P mon L U V bez⟩

end EAC.ResultI.Toric16.Kummer
end
