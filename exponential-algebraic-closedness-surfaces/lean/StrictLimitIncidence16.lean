module
public import StrictTranslatedInitial15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
namespace EAC.ResultI.Return14
variable {n m q:ℕ}
/-- Incidence completeness of the limit Chow form. Roots of the limiting
incidence polynomial are limits of actual incidences through compact normalized
points, INCLUDING components on the toric boundary. -/
theorem limit_incidence (v:HExp q (n+1) m) (C:ℕ→Vec m) (s:Vec m)
    (Y:ℕ→Set (Vec (n+1))) (co:Tendsto C atTop (𝓝 s)) (inc:∀j,Y j⊆HSupport v (C j))
    (hit:∀j H,HEval v (C j) H=0→∃y∈Y j,‖y‖=1∧Through H y) (nz:∃J,HEval v s J≠0):
    ∀H,HEval v s H=0 ↔∃z∈HSupport v s,‖z‖=1 ∧Through H z:=by
  intro H
  refine ⟨fun hroot=>?_,fun ⟨z,hz,_,thr⟩=>hz H thr⟩
  obtain ⟨J,hJ⟩:=nz
  let P j := pencil (pencilBasis v H J) (C j)
  obtain ⟨M,deg⟩ := pencil_bound v H J
  have ev (t:ℂ) : Tendsto (fun j=>(P j).eval t) atTop (𝓝 (HEval v s (affinePencil H J t))) := by
    simp only [P,basis_eval]
    have hh : Tendsto (fun j : ℕ=>(C j,affinePencil H J t)) atTop (𝓝 (s,affinePencil H J t)) := co.prodMk_nhds tendsto_const_nhds
    exact (heval_ct v).continuousAt.tendsto.comp hh
  have e0 : affinePencil H J 0=H := by ext; simp [affinePencil]
  have e1 : affinePencil H J 1=J := by ext; simp [affinePencil]
  have zero : Tendsto (fun j=>(P j).eval 0) atTop (𝓝 0) := by simpa only [e0,hroot] using ev 0
  have live : Tendsto (fun j=>(P j).eval 1) atTop (𝓝 (HEval v s J)) := by simpa only [e1] using ev 1
  let δ (k:ℕ):ℝ:=1/((k:ℝ)+1)
  have dp (k:ℕ):0<δ k:=by dsimp [δ];positivity
  have pick (k:ℕ):∃j≥k,∃t:ℂ,(P j).eval t=0 ∧ dist 0 t<δ k:=
    frequently_atTop.mp (pencil_roots P 0 1 hJ (fun j=>deg _) zero live (δ k) (dp k)).frequently k
  choose j large t root near using pick
  choose y mem normy thy using fun k=>hit (j k) (affinePencil H J (t k)) (basis_eval v H J (C (j k)) (t k) ▸ root k)
  have top : Tendsto j atTop atTop := tendsto_atTop_mono large tendsto_id
  have tl : Tendsto t atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _=>dist_nonneg) (fun i=>(dist_comm _ _).trans_le (near i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have sphere (k:ℕ) : y k∈sphere (0:Vec (n+1)) 1 := by simpa [mem_sphere] using normy k
  obtain ⟨z,sz,b,mono,lim⟩ := (isCompact_sphere (0:Vec (n+1)) 1).tendsto_subseq sphere
  have zn : z≠0 := by intro eq; simp [eq,mem_sphere] at sz
  have sup := projective_upper v C s Y co inc (top.comp mono.tendsto_atTop) (fun k=>mem (b k)) zn lim
  have hh (l : Fin q) : Tendsto (fun k=>affinePencil H J (t (b k)) l) atTop (𝓝 (H l)) := by
    have cc : Continuous (fun u=>affinePencil H J u l) := by unfold affinePencil; fun_prop
    simpa only [e0,Function.comp_def] using cc.continuousAt.tendsto.comp (tl.comp mono.tendsto_atTop)
  have hz : Through H z := by
    intro l
    have dd := dot_ct.continuousAt.tendsto.comp ((hh l).prodMk_nhds lim)
    exact tendsto_nhds_unique dd (tendsto_const_nhds.congr' (.of_forall fun k=>(thy (b k) l).symm))
  exact ⟨z,sup,by simpa [mem_sphere] using sz,hz⟩
end EAC.ResultI.Return14
end
