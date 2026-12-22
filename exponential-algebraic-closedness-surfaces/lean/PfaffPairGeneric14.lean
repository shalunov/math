module
public import PfaffPairBank14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Pair14
variable {I J U : Type} {d:ℕ}
theorem coeff_cont [TopologicalSpace U] (p : MvPolynomial I ℝ) {x:U→I→ℝ} (hx:∀i,Continuous (fun u=>x u i)) :
    Continuous (fun u=>eval (x u) p) := by
  induction p using MvPolynomial.induction_on with
  | C p=>simpa using (show Continuous (fun _:U=>p) from continuous_const)
  | add p s hp hs=>simpa only [map_add,Pi.add_def] using hp.add hs
  | mul_X p i hp=>simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (hx i)
theorem read_cont [TopologicalSpace U] (p:ParamPoly I d) {x:U→I→ℝ} {z:U→Space d}
    (hx:∀i,Continuous (fun u=>x u i)) (hz:∀i,Continuous (fun u=>z u i)) :
    Continuous (fun u=>readPoly p (x u) (z u)) := by
  induction p using MvPolynomial.induction_on with
  | C p=>simpa only [readPoly,specialise,map_C,eval_C] using coeff_cont p hx
  | add p s hp hs=>simpa only [readPoly,map_add,Pi.add_def] using hp.add hs
  | mul_X p i hp=>simpa only [readPoly,specialise,map_mul,map_X,eval_X,Pi.mul_def] using hp.mul (hz i)
def good (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (D:Set (Space 2)) (j k:J) :=
  {v | ∀z∈D,meet e a b q v j z→meet e a b q v k z→nz e a b q v j k z}
theorem good_open (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) {D:Set (Space 2)} (cp:IsCompact D) (j k:J) :
    IsOpen (good e a b q D j k) := by
  let S := (J→ℝ×ℝ)×Space 2
  have arg (i:Fin 2) : Continuous (fun w:S=>w.2 i) := (continuous_apply i).comp continuous_snd
  have cv (m:J) : Continuous (fun w:S=>val e a b q m w.2) := by
    have h (p:ParamPoly I 2) := read_cont p (x:=fun _:S=>q) (fun _=>continuous_const) arg
    cases E:e m
    · simpa [val,value,E,Pi.sub_def,Function.comp_def] using (h (b m)).sub (Real.continuous_arctan.comp (h (a m)))
    simpa [val,value,E,Pi.sub_def,Function.comp_def] using (h (b m)).sub (Real.continuous_exp.comp (h (a m)))
  have cvv (m:J) : Continuous (fun w:S=>w.1 m) := (continuous_apply m).comp continuous_fst
  have cm (m:J) : IsClosed {w:S|meet e a b q w.1 m w.2} := isClosed_eq (cv m) ((cvv m).fst.add ((cvv m).snd.mul (arg 1)))
  have cc (i:TPar I J) : Continuous (fun w:S=>pack q w.1 i) := by
    rcases i with i|⟨j,t⟩
    · exact continuous_const
    cases t
    · exact (cvv j).fst
    exact (cvv j).snd
  have cd := read_cont (contact (sys e a b j k)) cc arg
  have os : IsOpen {w:S|meet e a b q w.1 j w.2→meet e a b q w.1 k w.2→nz e a b q w.1 j k w.2} := by
    have oo := ((cm j).inter ((cm k).inter (isClosed_eq cd (continuous_const (y:=(0:ℝ)))))).isOpen_compl
    convert! oo using 1;ext w
    simp [nz,not_and]
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  exact cp.eventually_forall_of_forall_eventually (fun z hz=>os.mem_nhds (show _ from hv z hz))

def selectL [Fintype J] (j k:J) : (J→ℝ)→L[ℝ] Space 2 :=
  ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj (sel j k i))
theorem select_onto [Fintype J] (j k:J) (ne:j≠k) : Function.Surjective (selectL j k) := by
  classical
  intro z;refine ⟨fun i=>if i=k then z 0 else z 1,?_⟩
  funext i;fin_cases i <;> simp [selectL,sel,ne]
theorem good_dense [Fintype J] (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (D:Set (Space 2)) (j k:J) (ne:j≠k) :
    Dense (good e a b q D j k) := by
  intro v
  let s := fun m=>(v m).2
  let g := G e a b q s j k
  have dense : Dense {h : Space 2 | ∀z,g z=h→(fderiv ℝ g z).det≠0} :=
    fun h=> (frequent_regular g ((G_smooth ..).differentiable (by simp)) h).mem_closure
  have pre := dense.preimage ((selectL j k).isOpenMap (select_onto j k ne))
  let put := fun (h:J→ℝ) m=>(h m,s m)
  have hc : Continuous put := continuous_pi (fun i=>(continuous_apply i).prodMk continuous_const)
  have map : MapsTo put ((selectL j k) ⁻¹' {h : Space 2 | ∀z,g z=h→(fderiv ℝ g z).det≠0}) (good e a b q D j k) := by
    intro h hh z _ hj hk
    apply ok e a b q (put h) j k z hj hk
    apply hh z
    funext i
    have row (i:Fin 2) (p:meet e a b q (put h) (sel j k i) z) : g z i = selectL j k h i := by
      change eval z (tilted (b (sel j k i)) q (s (sel j k i)))-value _ (eval z (specialise q (a (sel j k i))))=h (sel j k i)
      simp only [tilted,map_sub,map_mul,eval_C,eval_X]
      change eval z (specialise q (b (sel j k i)))-value _ (eval z (specialise q (a (sel j k i))))=h (sel j k i)+s (sel j k i)*z 1 at p
      linarith
    fin_cases i
    · exact row 0 hk
    exact row 1 hj
  exact map.closure hc (pre (fun m=>(v m).1))
/-- On a compact spatial window the *same* open dense intercept/slope
set gives a uniform bound on every distinct pair of shifted levels. -/
theorem pair_generic [Fintype I] [Fintype J] (e:J→Bool) (a b:J→ParamPoly I 2) :
    ∃K,∀q,∀D:Set (Space 2),IsCompact D→∃V:Set (J→ℝ×ℝ),IsOpen V ∧ Dense V ∧
      ∀v∈V,∀j k:J,j≠k→Size (fun z=>z∈D ∧ meet e a b q v j z ∧ meet e a b q v k z) K := by
  classical
  choose K H using bound e a b
  refine ⟨∑j,∑k,K j k,?_⟩
  intro q D cp
  let F (j k:J) := if j=k then univ else good e a b q D j k
  have op (j k:J) : IsOpen (F j k) := by by_cases eq:j=k <;> simp [F,eq,good_open e a b q cp]
  have dn (j k:J) : Dense (F j k) := by by_cases eq:j=k <;> simp [F,eq,good_dense e a b q D j k]
  let V := ⋂ j,⋂ k,F j k
  have ov : IsOpen V := isOpen_iInter_of_finite (fun j=>isOpen_iInter_of_finite (op j))
  have rv : V ∈ residual (J→ℝ×ℝ) := by
    simp only [V,Filter.iInter_mem]
    exact fun j k=>residual_of_dense_open (op j k) (dn j k)
  refine ⟨V,ov,dense_of_mem_residual rv,?_⟩
  intro v hv j k ne s' hs
  have gg := (mem_iInter.mp (mem_iInter.mp hv j) k)
  simp only [F,if_neg ne] at gg
  have small := H j k q v s' (fun z hz=>by obtain ⟨inD,mj,mk⟩:=hs z hz;exact ⟨mj,mk,gg z inD mj mk⟩)
  exact small.trans ((Finset.single_le_sum (f:=fun l=>K j l) (by simp) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f:=fun l=>∑h,K l h) (by simp) (Finset.mem_univ j)))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Pair14
end
