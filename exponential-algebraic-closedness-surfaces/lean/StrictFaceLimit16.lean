module
public import StrictLexInitial16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14
variable {n m q:ℕ}
def rayTime (j:ℕ):ℝ:=(j:ℝ)+1
def faceDir (u:Space n) (j:ℕ):Vec (n+1):=expV (realShift (fun _:ℝ=>negHead (rayTime j • u)) 0)
def costDir (V:HExp q (n+1) m) (u:Space n) (i:Fin m):ℝ:=qaxis (tailWeight (exponentRow V i)) u
theorem face_scaled (V:HExp q (n+1) m) (c:Vec m) (u:Space n) (j:ℕ) (i:Fin m):
    scaledRecord V c (faceDir u j) i=c i*(Real.exp (-rayTime j * costDir V u i):ℂ):=by
  unfold faceDir;rw [exp_scaled,←weight_real,tail_eval,←qrow_apply,map_smul,smul_eq_mul]
  simp [costDir,Complex.ofReal_exp]
theorem face_limit (V:HExp q (n+1) m) (c:Vec m) (live:c≠0) (u:Space n):
    ∃a:ℕ→ℂ,(∀j,a j≠0) ∧ Tendsto (fun j=>a j • scaledRecord V c (faceDir u j)) atTop (𝓝 (inCoeff c (costDir V u))) ∧
      inCoeff c (costDir V u)≠0:=by
  classical
  let B:Finset (Fin m):=Finset.univ.filter (fun i=>c i≠0)
  have ne:B.Nonempty:=by
    by_contra emp
    apply live;ext i
    by_contra non
    exact emp ⟨i,by simpa [B] using non⟩
  obtain ⟨j,jmem,less⟩:=B.exists_min_image (costDir V u) ne
  have lowest:low c (costDir V u) j:=⟨(Finset.mem_filter.mp jmem).2,fun i hi=>less i (by simp [B,hi])⟩
  let a (k:ℕ):ℂ:=(Real.exp (rayTime k*costDir V u j):ℂ)
  refine ⟨a,fun _=>Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _),tendsto_pi_nhds.mpr (fun i=>?_),fun zero=>(inCoeff_ne.mpr lowest) (congrFun zero j)⟩
  have he (k):a k*(scaledRecord V c (faceDir u k) i) = c i*(Real.exp ((costDir V u j-costDir V u i)*rayTime k):ℂ):=by
    rw [face_scaled,sub_mul,show costDir V u j*rayTime k-costDir V u i*rayTime k=rayTime k*costDir V u j+(-rayTime k*costDir V u i) by ring,Real.exp_add,Complex.ofReal_mul]
    unfold a;ring
  simp only [Pi.smul_apply,smul_eq_mul,he]
  by_cases nz:c i=0
  · simpa [inCoeff,low,nz] using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(0:ℂ)))
  by_cases eq:costDir V u j=costDir V u i
  · have lowi:low c (costDir V u) i:=⟨nz,fun h hn=>eq ▸ lowest.2 h hn⟩
    simpa [inCoeff,lowi,eq] using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=c i))
  · have neg:costDir V u j-costDir V u i<0:=sub_neg.mpr (lt_of_le_of_ne (lowest.2 i nz) eq)
    have bad:¬low c (costDir V u) i:=fun h=>neg.not_ge (sub_nonneg.mpr (h.2 j lowest.1))
    have tm:Tendsto rayTime atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have el:=Real.tendsto_exp_atBot.comp (tm.const_mul_atTop_of_neg neg)
    simpa [inCoeff,bad,Function.comp_def] using (tendsto_const_nhds (x:=c i)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp el)
end EAC.ResultI.Phase15
end
