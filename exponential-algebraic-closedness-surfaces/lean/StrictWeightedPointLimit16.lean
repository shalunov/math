module
public import StrictActualFaceWeight16
public import StrictReverseFace16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {n m q:ℕ}
def weightDiag (w:Space n) (t:ℝ):Vec (n+1):=expV (realShift (fun _:ℝ=>negHead (t • w)) 0)
theorem weight_scaled (V:HExp q (n+1) m) (c:Vec m) (w:Space n) (t:ℝ) (i):
    scaledRecord V c (weightDiag w t) i=c i*(Real.exp (-t*costDir V w i):ℂ):=by
  unfold weightDiag
  rw [exp_scaled,←weight_real,tail_eval,←qrow_apply,map_smul,smul_eq_mul]
  simp [costDir,Complex.ofReal_exp]
def arcCoeffs (U:ℕ→Vec m) (b:Fin m→ℝ) (t:ℕ→ℝ) (j:ℕ):Vec m:=fun i=>U j i*(Real.exp (-t j*b i):ℂ)

/-- Closedness of actual hyperplane-Chow incidence after scaling at an
arbitrary cofinal real rate, including moving prior-mask coefficients. -/
theorem weighted_point_limit (V:HExp q (n+1) m) (t:ℕ→ℝ) (ht:Tendsto t atTop atTop)
    (b:Fin m→ℝ) (U:ℕ→Vec m) (c:Vec m) (live:c≠0)
    (uc:Tendsto U atTop (𝓝 c)) (dead:∀i,c i=0→∀ᶠ j in atTop,U j i=0)
    (w:Space n) (Y:ℕ→Vec n) (y:Vec n) (tor:Torus y)
    (points:∀j,(0,Y j)∈toricSupport V (arcCoeffs U b t j))
    (yl:Tendsto (fun j i=>(Real.exp (-t j*w i):ℂ)*Y j i) atTop (𝓝 y)):
    (0,y)∈toricSupport V (inCoeff c (fun i=>b i+costDir V w i)):=by
  classical
  let e(i:Fin m):ℝ:=b i+costDir V w i
  let S:Finset (Fin m):=Finset.univ.filter (fun i=>c i≠0)
  have ne:S.Nonempty:=by
    by_contra emp
    apply live;ext i
    by_contra non
    exact emp ⟨i,by simpa [S] using non⟩
  obtain ⟨k,km,kle⟩:=S.exists_min_image e ne
  have lowk:low c e k:=⟨(Finset.mem_filter.mp km).2,fun i hi=>kle i (by simp [S,hi])⟩
  let A (j:ℕ):Vec m:=(Real.exp (t j*e k):ℂ) • scaledRecord V (arcCoeffs U b t j) (weightDiag w (t j))
  have ae (j i):A j i=U j i*(Real.exp ((e k-e i)*t j):ℂ):=by
    simp only [A,Pi.smul_apply,smul_eq_mul,weight_scaled,arcCoeffs]
    rw [show (e k-e i)*t j=t j*e k+(-t j*b i)+(-t j*costDir V w i) by dsimp [e];ring,
      Real.exp_add,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  have al:Tendsto A atTop (𝓝 (inCoeff c e)):=by
    refine tendsto_pi_nhds.mpr fun i=>?_
    have ui:=tendsto_pi_nhds.mp uc i
    by_cases zero:c i=0
    · have n:¬low c e i:=fun h=>h.1 zero
      refine (show Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 (inCoeff c e i)) by simp [inCoeff,n]).congr' ?_
      filter_upwards [dead i zero] with j dj
      simp [ae,dj]
    by_cases same:e k=e i
    · have li:low c e i:=⟨zero,fun h hn=>same ▸ lowk.2 h hn⟩
      apply (show Tendsto (fun j=>U j i) atTop (𝓝 (inCoeff c e i)) by simpa [inCoeff,li] using ui).congr'
      exact .of_forall fun j=>by simp [ae,same]
    · have neg:e k-e i<0:=sub_neg.mpr (lt_of_le_of_ne (lowk.2 i zero) same)
      have ni:¬low c e i:=fun h=>neg.not_ge (sub_nonneg.mpr (h.2 k lowk.1))
      have ex:=Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg neg)
      have pr:=ui.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp ex)
      simpa [ae,inCoeff,ni,Function.comp_def] using pr
  let z(j:ℕ):Vec n:=fun i=>(Real.exp (-t j*w i):ℂ)*Y j i
  have inside(j:ℕ):Fin.cons 1 (z j)∈HSupport V (A j):=by
    dsimp only [A]
    rw [heval_smul_support _ _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
    have eq:diagV (weightDiag w (t j)) (Fin.cons 1 (Y j))=Fin.cons 1 (z j):=by
      funext i;refine Fin.cases ?_ (fun k=>?_) i
      · simp [diagV,weightDiag,expV,realShift,negHead]
      · simp [diagV,z,weightDiag,expV,realShift,negHead,Complex.ofReal_exp]
    exact eq ▸ (scaled_support V _ _ (fun _=>Complex.exp_ne_zero _) _).mpr (points j).2.2
  have lift:Tendsto (fun j=>Fin.cons (1:ℂ) (z j)) atTop (𝓝 (Fin.cons 1 y:Vec (n+1))):=by
    apply tendsto_pi_nhds.mpr;intro i;refine Fin.cases ?_ (fun k=>?_) i
    · simpa only [Fin.cons_zero] using (tendsto_const_nhds (x:=(1:ℂ)) (f:=atTop (α:=ℕ)))
    · simpa only [Fin.cons_succ] using tendsto_pi_nhds.mp yl k
  refine ⟨rfl,tor,?_⟩
  exact projective_upper V A _ (fun j=>HSupport V (A j)) al (fun _=>Subset.rfl) (tendsto_id (α:=ℕ) (x:=atTop)) inside (fun h=>one_ne_zero (congrFun h 0)) lift
end EAC.ResultI.Phase15
end

