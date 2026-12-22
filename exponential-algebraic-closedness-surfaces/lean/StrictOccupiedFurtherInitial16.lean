module
public import StrictWeightedPointLimit16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
variable {m n q d:ℕ}
theorem realClock_zpow (s:ℝ) (e:ℤ):(Real.exp (-s):ℂ)^e=(Real.exp (-s*(e:ℝ)):ℂ):=by
  rw [Complex.ofReal_exp,←Complex.exp_int_mul,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

/-- Every generically occupied mask yields an ACTUAL rational further
initial with a torus point. Its only extra O1 requests are a finite bank of
polynomial coefficients and one principal-open condition on the same base. -/
theorem occupied_mask_initial (V:HExp q (n+1) m) (A:Fin m→R) (an:A≠0)
    (dense:∀r:R,r≠0→∃τ:R→ₐ[ℂ]ℂ,τ r≠0∧(toricSupport V (fun i=>τ (A i))).Nonempty):
    ∃(P:Fin n→Polynomial R),(∀i,P i≠0)∧∃h:R,h≠0∧
    ∀(τ:Vec (d+1)→R→ₐ[ℂ]ℂ) (x:Vec (d+1))
      (a:∀i,↥(P i).support→ℤ) (u:∀i,↥(P i).support→Vec (d+1)→ℂ),
      (∀i (j:↥(P i).support),OrderUnit (fun z=>τ z ((P i).coeff j.val)) x (a i j) (u i j))→
    ∀(ord:Fin m→ℤ) (v:Fin m→Vec (d+1)→ℂ),
      (∀i,A i≠0→OrderUnit (fun z=>τ z (A i)) x (ord i) (v i))→
    ∀(p:ℕ→Vec (d+1)) (t:ℕ→ℝ),Tendsto p atTop (𝓝 x)→Tendsto t atTop atTop→
      (∀ᶠ j in atTop,p j 0=(Real.exp (-t j):ℂ))→(∀ᶠ j in atTop,τ (p j) h≠0)→
    ∃w:Fin n→ℚ,(toricSupport V (inCoeff (fun i=>if A i=0 then 0 else v i x)
       (fun i=>(ord i:ℝ)+costDir V (fun k=>(w k:ℝ)) i))).Nonempty:=by
  classical
  obtain ⟨P,pn,h,hn,sel⟩:=chow_face_multisection V A dense
  refine ⟨P,pn,h,hn,?_⟩
  intro τ x a u op ord v ov p t pl tl clock live
  obtain ⟨w,φ,ph,Y,points,y,tor,yl⟩:=actual_face_weight V A P pn h sel τ x a u op p t pl clock live
  let c(i:Fin m):ℂ:=if A i=0 then 0 else v i x
  have cn(i):c i≠0↔A i≠0:=by
    by_cases hi:A i=0
    · simp [c,hi]
    · simp [c,hi,(ov i hi).2.1]
  have nc:c≠0:=by
    intro z;apply an;funext i
    by_contra hi;exact ((cn i).mpr hi) (congrFun z i)
  let T(j:ℕ):ℝ:=t (φ j)
  let U(j:ℕ)(i:Fin m):ℂ:=τ (p (φ j)) (A i)/(Real.exp (-T j*(ord i:ℝ)):ℂ)
  have un:Tendsto U atTop (𝓝 c):=by
    apply tendsto_pi_nhds.mpr;intro i
    by_cases hi:A i=0
    · simp [U,c,hi]
    have unit:=ov i hi
    have vu:Tendsto (fun j=>v i (p (φ j))) atTop (𝓝 (c i)):=by
      simpa [c,hi,Function.comp_def] using unit.1.continuousAt.tendsto.comp (pl.comp ph)
    apply vu.congr'
    filter_upwards [ph.eventually (pl.eventually unit.2.2),ph.eventually clock] with j val clk
    have nz:p (φ j) 0≠0:=clk.trans_ne (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    unfold U
    rw [show τ (p (φ j)) (A i)=(p (φ j) 0)^ord i*v i (p (φ j)) from val nz,clk,realClock_zpow]
    change _=_/(Real.exp (-t (φ j)*(ord i:ℝ)):ℂ)
    field_simp
  have de(i)(hi:c i=0):∀ᶠ j in atTop,U j i=0:=by
    have az:A i=0:=by_contra (fun h=>((cn i).mpr h) hi)
    simp [U,az]
  have pts(j:ℕ):(0,Y j)∈toricSupport V (arcCoeffs U (fun i=>(ord i:ℝ)) T j):=by
    have eq:arcCoeffs U (fun i=>(ord i:ℝ)) T j=(fun i=>τ (p (φ j)) (A i)):=by
      funext i
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    rw [eq];exact points j
  exact ⟨w,⟨_,weighted_point_limit V T (tl.comp ph) _ U c nc un de (fun i=>(w i:ℝ)) Y y tor pts yl⟩⟩
end EAC.ResultI.Phase15
end

