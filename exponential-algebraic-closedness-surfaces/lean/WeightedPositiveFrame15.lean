module
public import WeightedSurfaceTrace15
public import WeightedReadoutPolynomial15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
def surfaceTraceR (S:Set (Vec n)) (π:Vec n→Vec 2) (f:Vec n→ℝ)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℝ):Vec 2→ℝ:=
  frameTrace S π (fun g v=>f (g v)*(chartMixed A B a b g v).toReal)

theorem surfaceTraceR_pos (S:Set (Vec n)) (π:Vec n→Vec 2) (f:Vec n→ℝ) (fn:∀x,0≤f x)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℝ) (v:Vec 2):0≤surfaceTraceR S π f A B a b v:=by
  by_cases h:Nonempty (FiberFrame S π v)
  · simp only [surfaceTraceR,frameTrace,dif_pos h];exact Finset.sum_nonneg fun j _=>mul_nonneg (fn _) ENNReal.toReal_nonneg
  · simp [surfaceTraceR,frameTrace,h]

theorem surfaceTraceR_integral {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) (π:Vec n→Vec 2)
    (f:Vec n→ℝ) (fc:Continuous f) (fk:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {a b:ℝ} (ap:0<a) (bp:0<b):
    Integrable (surfaceTraceR S π f A B a b) volume ∧
      (∫v,surfaceTraceR S π f A B a b v)=16*(leviAction S π emptyRows emptyRows (fun x=>(f x:ℂ)) (wall A a) (wall B b)).re:=by
  let F:=fun x=>(f x:ℂ)
  have Fs:Continuous F:=Complex.continuous_ofReal.comp fc
  have Fk:HasCompactSupport F:=fk.comp_left Complex.ofReal_zero
  let H:=frameTrace S π (fun g v=>F (g v)*((chartMixed A B a b g v).toReal:ℂ))
  have rr(v): (H v).re=surfaceTraceR S π f A B a b v:=by
    by_cases h:Nonempty (FiberFrame S π v)
    · simp [H,surfaceTraceR,frameTrace,h,Complex.re_sum,F,←Complex.ofReal_mul]
    · simp [H,surfaceTraceR,frameTrace,h]
  let P:=fun (s:J×J×I×I)=>mixedBank A B emptyRows s.2.2.1 s.2.2.2 s.1 s.2.1
  let w:=fun (s:J×J×I×I) y=>F y*mixedWeight A B a b y s.2.2.1 s.2.2.2 s.1 s.2.1
  have i (s):Integrable (frameTrace S π (coeffForm (w s) (P s) (P s))) volume:=
    coeffForm_integrable S pr up π _ _ _ (Fs.mul (((pairWeight_smooth A a s.2.2.1 s.2.2.2).continuous.mul (pairWeight_smooth B b s.1 s.2.1).continuous).div_const _)) Fk.mul_right
  have eq (v):16*(∑s,frameTrace S π (coeffForm (w s) (P s) (P s)) v)=H v:=by
    by_cases h:Nonempty (FiberFrame S π v)
    · simp only [H,frameTrace,dif_pos h];rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro j _
      simpa only [Fintype.sum_prod_type] using surface_density A B ap bp F _ v ((Classical.choice h).good.self_of_nhds.1 j)
    · simp [H,frameTrace,h]
  have ih:Integrable H volume:=((integrable_finsetSum Finset.univ (fun s _=>i s)).const_mul (16:ℂ)).congr (ae_of_all _ eq)
  refine ⟨ih.re.congr (ae_of_all _ rr),?_⟩
  have ee:=congrArg Complex.re (surface_trace S pr up π F Fs Fk A B ap bp)
  change _=(∫v,H v).re at ee
  rw [←show (∫v,(H v).re)=(∫v,H v).re from integral_re ih] at ee
  simpa only [rr,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] using ee.symm

theorem point_into_trace {S:Set (Vec n)} (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J)
    (f:Vec n→ℝ) (fn:∀x,0≤f x) (v:Vec 2) (x:Vec n) (xs:x∈S) (fx:f x=1)
    (px:(fun r=>eval x (edgePolys A B i j k l r))=v)
    (fr:Nonempty (FiberFrame S (fun x r=>eval x (edgePolys A B i j k l r)) v))
    {a:ℝ} (ap:0<a) (c b:ℝ)
    (hi:∀s,imaginary A s x ≤ imaginary A i x+c*a) (hj:∀s,imaginary A s x ≤ imaginary A j x+c*a)
    (hk:∀s,imaginary B s x ≤ imaginary B k x+b*a) (hl:∀s,imaginary B s x ≤ imaginary B l x+b*a):
    ((Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*a))*((Real.exp (-b)/(Fintype.card J:ℝ))^2/(2*a)) ≤
    surfaceTraceR S (fun x r=>eval x (edgePolys A B i j k l r)) f A B a a v:=by
  let π:=fun x:Vec n=>fun r=>eval x (edgePolys A B i j k l r)
  let F:=Classical.choice fr
  have mem:x∈S∩π ⁻¹' {v}:=⟨xs,px⟩
  rw [F.good.self_of_nhds.2.2] at mem;obtain ⟨h,hit⟩:=mem
  change F.g h v=x at hit
  have same:projected (edgePolys A B i j k l) (F.g h)=ᶠ[𝓝 v]id:=by
    filter_upwards [F.good] with z hz;exact (show F.g h z∈S∩π ⁻¹' {z} from hz.2.2 ▸ ⟨h,rfl⟩).2
  let d:=fderiv ℂ (F.g h) v
  have jac:edgeMinor A B i j k l (d (StrictCone.axis 0)) (d (StrictCone.axis 1))=1:=by
    rw [←minor_jac A B i j k l _ v (F.good.self_of_nhds.1 h).differentiableAt,same.fderiv_eq,fderiv_id]
    change LinearMap.det (LinearMap.id (R:=ℂ) (M:=Vec 2))=1;simp
  have one:=mixed_one_pair A B ap ap x (d (StrictCone.axis 0)) (d (StrictCone.axis 1)) i j k l c b hi hj hk hl
  rw [jac,norm_one,one_pow,mul_one] at one
  have le:=Finset.single_le_sum (f:=fun s:F.J=>f (F.g s v)*(chartMixed A B a a (F.g s) v).toReal)
    (fun s _=>mul_nonneg (fn _) ENNReal.toReal_nonneg) (Finset.mem_univ h)
  have term:f (F.g h v)*(chartMixed A B a a (F.g h) v).toReal=(mixedLevi (potential (imaginary A) a) (potential (imaginary B) a) x (d (StrictCone.axis 0)) (d (StrictCone.axis 1))).re:=by
    rw [chartMixed,ENNReal.toReal_ofReal (mixed_nonneg A B ap ap ..),hit,fx,one_mul]
  rw [term] at le;exact one.trans (by simpa only [surfaceTraceR,frameTrace,dif_pos fr] using le)
end EAC.ResultI.Weighted15.Fan
end
