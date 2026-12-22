module
public import StrictInitialSupport16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {n m q:ℕ}
def restoreFace (u:Space n) (j:ℕ) (y:Vec (n+1)):Vec n:=fun i=>(Real.exp (rayTime j*u i):ℂ)*(affinePart y i)
theorem restore_support (V:HExp q (n+1) m) (c:Vec m) (u:Space n) (j:ℕ) {y:Vec (n+1)}
    (mem:y∈HSupport V (scaledRecord V c (faceDir u j))) (hy:y 0≠0):Fin.cons 1 (restoreFace u j y)∈HSupport V c:=by
  let D:=faceDir u j
  have de:diagV D (Fin.cons 1 (restoreFace u j y))=(y 0)⁻¹ • y:=by
    funext i;refine Fin.cases ?_ (fun k=>?_) i
    · simp [diagV,D,face_dir_zero,hy]
    · simp only [diagV,D,Fin.cons_succ,face_dir_succ,restoreFace,affinePart,Pi.smul_apply,smul_eq_mul]
      rw [neg_mul,Real.exp_neg,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)),one_mul,div_eq_inv_mul]
  exact (scaled_support V c D (fun _=>Complex.exp_ne_zero _) _).1 (de ▸ (support_nonzero_smul _ _ y _ (inv_ne_zero hy)).2 mem)

/-- A toric point of a genuine Chow-face initial gives an ACTUAL logarithmic
escape sequence in the original toric support and hence a direction in its
Laurent tropicalization. Boundary-only points do not enter the conclusion. -/
theorem face_tropical (V:HExp q (n+1) m) {c:Vec m} (inj:Function.Injective V) (live:c≠0)
    (complete:incidenceComplete V c) (u:Space n) (tor:(toricSupport V (inCoeff c (costDir V u))).Nonempty):
    u∈Trop (toricSupport V c):=by
  classical
  obtain ⟨z,_,tz,hit⟩:=tor
  obtain ⟨a,na,lim,nn⟩:=face_limit V c live u
  let C (j:ℕ):=a j • scaledRecord V c (faceDir u j)
  have ic (j):incidenceComplete V (C j):=heval_smul_complete _ (scaled_complete _ _ complete _ (fun _=>Complex.exp_ne_zero _)) _ (na j)
  have approxim:=actual_lower_chow V C _ (fun j=>HSupport V (C j)) lim (fun _=>Subset.rfl) (fun j H=>(ic j H).mp)
    (distinct_live inj nn) z.2 hit
  have nt:∀ᶠ v:Vec n in 𝓝 z.2,Torus v:=eventually_all.mpr (fun i=>(continuous_apply i).continuousAt.eventually_ne (tz i))
  obtain ⟨ε,ep,small⟩:=Metric.mem_nhds_iff.mp nt
  let rad (l:ℕ):ℝ:=min ε (1/((l:ℝ)+1))
  have radpos (l):0<rad l:=lt_min ep (by positivity)
  have pick (l:ℕ):∃j≥l,∃y∈HSupport V (C j),y 0≠0∧dist (affinePart y) z.2<rad l:=
    frequently_atTop.mp (approxim (rad l) (radpos l)).frequently l
  choose j large y inside cen near using pick
  have tr (l):Torus (affinePart (y l)):=small (show affinePart (y l)∈ball z.2 ε from (near l).trans_le (min_le_left ..))
  have yt:Tendsto (fun l=>affinePart (y l)) atTop (𝓝 z.2):=tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun l=>(near l).le.trans (min_le_right ..)) tendsto_one_div_add_atTop_nhds_zero_nat)
  let p (l:ℕ):Point n:=(0,restoreFace u (j l) (y l))
  have t (l):Torus (p l).2:=fun i=>mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (tr l i)
  have px (l):p l∈toricSupport V c:=⟨rfl,t l,restore_support V c u (j l) (by
    have h:=inside l;change y l∈HSupport V (a (j l) • _) at h;rwa [heval_smul_support _ _ _ (na _)] at h) (cen l)⟩
  have top:Tendsto (fun l=>rayTime (j l)) atTop atTop:=(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp (tendsto_atTop_mono large tendsto_id)
  have zero:=tendsto_inv_atTop_zero.comp top
  have pos (l):0<rayTime (j l):=by unfold rayTime;positivity
  apply log_limit p px t _ (fun l=>inv_pos.mpr (pos l)) zero u
  apply tendsto_pi_nhds.mpr;intro i
  have lt:=(Real.continuousAt_log (norm_ne_zero_iff.mpr (tz i))).tendsto.comp ((tendsto_pi_nhds.mp yt i).norm)
  have endlim:=tendsto_const_nhds.add (zero.mul lt) (a:=u i)
  change Tendsto (fun l=>(rayTime (j l))⁻¹*logvec (p l).2 i) atTop (𝓝 (u i))
  simpa only [zero_mul,add_zero] using endlim.congr (f₂:=fun l=>(rayTime (j l))⁻¹*logvec (p l).2 i) (fun l=>by
    change u i+_=_ *Real.log ‖(Real.exp (rayTime (j l)*u i):ℂ)*affinePart (y l) i‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (tr l i)),Real.log_exp]
    simp only [Function.comp_apply];field_simp [(pos l).ne'] <;> ring)
end EAC.ResultI.Phase15
end
