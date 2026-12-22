module
public import StrictHomogeneousChow14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q m : ℕ}

def centeredPlanes (a : Vec n) (c : Fin q × Fin n→ℂ) : HBlocks q (n+1) :=
  fun l=>Fin.cons (-(∑i,c (l,i)*a i)) (fun i=>c (l,i))
theorem centered_eq (a : Vec n) (c : Fin q × Fin n→ℂ) (y : Vec (n+1)) (l : Fin q) :
    hdot (centeredPlanes a c l) y = ∑i,c (l,i)*direction a y i := by
  unfold hdot centeredPlanes direction
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  ring

def affinePart (y : Vec (n+1)) : Vec n := fun i=>y i.succ/y 0
theorem affine_ct {y : Vec (n+1)} (nz : y 0≠0) : ContinuousAt affinePart y := by
  apply continuousAt_pi.mpr
  intro i
  exact ((continuous_apply _).continuousAt.div (continuous_apply _).continuousAt nz :
    ContinuousAt (fun w:Vec (n+1)=> w i.succ/w 0) y)

set_option maxHeartbeats 1200000 in
/-- Lower convergence of actual projective Chow supports at every affine
limit point. Only the defining Chow incidence equivalence on approximants
is used; the limit need not be reduced, transverse, smooth, of
constant local multiplicity or separately flat. Points at infinity are
retained during the compactness argument and ruled out by a proved
generic projective separation, not an assumed compact affine slice. -/
theorem lower_chow (v : HExp q (n+1) m) (C : ℕ→Vec m) (s : Vec m)
    (Y : ℕ→Set (Vec (n+1))) (co : Tendsto C atTop (𝓝 s))
    (inc : ∀j,Y j ⊆ HSupport v (C j))
    (hit : ∀j H,HEval v (C j) H=0→∃y∈Y j,‖y‖=1∧Through H y)
    (nonzero : ∃J,HEval v s J≠0)
    (dim : ∀p,¬AtLeast (normalizedChart (HSupport v s) p) id q)
    (a : Vec n) (inSupport : Fin.cons 1 a∈HSupport v s) :
    ∀ε:ℝ,0<ε→∀ᶠ j in atTop,∃y∈Y j,y 0≠0∧dist (affinePart y) a<ε := by
  obtain ⟨c,cut⟩:=projective_separators _ dim a
  let H := centeredPlanes a c
  have thr : Through H (Fin.cons 1 a) := by
    intro l
    rw [centered_eq]
    simp [direction]
  have hroot := inSupport H thr
  obtain ⟨J,hJ⟩:=nonzero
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
  intro ε ep
  by_contra! bad
  let δ (k:ℕ) : ℝ := 1/((k:ℝ)+1)
  have dp (k) : 0<δ k := by dsimp [δ]; positivity
  let fail (j:ℕ) := ∀y∈Y j,y 0≠0→ ε≤dist (affinePart y) a
  have pick (k : ℕ) : ∃j≥k,fail j∧∃t:ℂ,(P j).eval t=0∧dist 0 t<δ k := by
    exact frequently_atTop.mp (bad.and_eventually (pencil_roots P 0 1 hJ (fun j=>deg _) zero live (δ k) (dp k))) k
  choose j large failj t root near using pick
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
  have prop := cut z sup (fun l=>(centered_eq a c z l) ▸ hz l)
  have nz : z 0≠0 := by intro h; apply zn; simpa [h] using prop
  have fin : affinePart z=a := by
    funext i
    have eq := congrFun prop i.succ
    change z i.succ / z 0 = a i
    apply (div_eq_iff nz).mpr
    simpa [mul_comm] using eq
  have aff := (affine_ct nz).tendsto.comp lim
  rw [fin] at aff
  have hi := ((tendsto_pi_nhds.mp lim 0).eventually_ne nz).and (Metric.tendsto_nhds.mp aff ε ep)
  obtain ⟨i,yi,cl⟩:=hi.exists
  exact cl.not_ge (failj (b i) _ (mem _) yi)
end EAC.ResultI.Return14
end
