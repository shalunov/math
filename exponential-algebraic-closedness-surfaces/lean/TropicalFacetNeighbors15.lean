module
public import TropicalGeometricFibre15
public import StrictFacetPencils15
@[expose] public section
noncomputable section
open Set Filter Topology Module
namespace EAC.ResultI.StrictCone
variable {n k:ℕ}

private theorem kernel_switch (A:Rows 2 n) (P:Rows k n) (ai:Indep A)
    (onto:Function.Surjective (fun z:(realRows A).ker=>realRows P z.val)):
    Function.Surjective (fun z:(realRows P).ker=>realRows A z.val):=by
  intro y;obtain ⟨v,vv⟩:=real_rank A ai y;obtain ⟨u,uu⟩:=onto (realRows P v)
  refine ⟨⟨v-u,by change realRows P (v-u)=0;rw [map_sub,show realRows P u=realRows P v from uu,sub_self]⟩,?_⟩
  change realRows A (v-u)=y
  rw [map_sub,show realRows A u=0 from u.2,sub_zero,vv]

private theorem lin_eq_of_real {P:Rows k n} (a b:Row n) (same:∀x∈(realRows P).ker,wt a x=wt b x):
    ∀z∈(integralRows P).ker,lin a z=lin b z:=by
  intro z hz
  have eq (i):lin (P i) z=0:=congrFun ((integralRows_apply P z).symm.trans hz) i
  have re (x:Row n):(lin x z).re=wt x (fun i=>(z i).re):=by simp [lin,wt,Complex.mul_re]
  have im (x:Row n):(lin x z).im=wt x (fun i=>(z i).im):=by simp [lin,wt,Complex.mul_im]
  apply Complex.ext
  · rw [re,re];apply same;funext i;rw [realRows_coord,←re,eq,Complex.zero_re];rfl
  · rw [im,im];apply same;funext i;rw [realRows_coord,←im,eq,Complex.zero_im];rfl

private theorem compose_lin {r} (a:Row r) (A:Rows r n) (z:Vec n):
  lin (rowCompose a A) z=lin a (integralRows A z):=by
  rw [integralRows_apply]
  simp only [lin,addMap,rowCompose,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring

/-- Relative facets whose linear span together is still proper in ker P
(in particular codimension-one adjacent top facets in a relative
codimension-two tropical variety) have the shared INTEGRAL conormal
required by the literal parent FacetChains predicate. -/
theorem conormal_of_relative_neighbors (P:Rows k n) (A B:Rows 2 n) (ai:Indep A) (bi:Indep B)
    (oa:Function.Surjective (fun z:(realRows A).ker=>realRows P z.val))
    (ob:Function.Surjective (fun z:(realRows B).ker=>realRows P z.val))
    (proper:¬ (realRows P).ker ≤ ((realRows A).ker ⊓ (realRows P).ker) ⊔ ((realRows B).ker ⊓ (realRows P).ker)):
    RelativeConormal P A B := by
  classical
  let Q:Rows (2+2) n:=Fin.append A B
  have stacked (x):realRows Q x=Fin.append (realRows A x) (realRows B x):=by
    funext i;refine Fin.addCases (motive:=fun i=>realRows Q x i=Fin.append (realRows A x) (realRows B x) i) ?_ ?_ i
    · intro j;rw [Fin.append_left,realRows_coord,realRows_coord];exact congrArg (fun a : Row n => wt a x) (Fin.append_left (fun i=>A i) (fun i=>B i) j)
    · intro j;rw [Fin.append_right,realRows_coord,realRows_coord];exact congrArg (fun a : Row n => wt a x) (Fin.append_right (fun i=>A i) (fun i=>B i) j)
  have deficient:¬Function.Surjective (fun x:(realRows P).ker=>realRows Q x.val):=by
    intro all;apply proper;intro x hx
    obtain ⟨y,eq⟩:=all (Fin.append (0:WeightCone 2) (realRows B x))
    change realRows Q y.val=_ at eq;rw [stacked] at eq
    have ay:realRows A y=0:=funext fun i=>by simpa using congrFun eq (i.castAdd 2)
    have byy:realRows B y=realRows B x:=funext fun i=>by simpa only [Fin.append_right] using congrFun eq (i.natAdd 2)
    apply Submodule.mem_sup.mpr
    refine ⟨y,⟨ay,y.2⟩,x-y,⟨?_,?_⟩,by abel⟩
    · change realRows B (x-y)=0;rw [map_sub,byy,sub_self]
    · change realRows P (x-y)=0;rw [map_sub,show realRows P y=0 from y.2,show realRows P x=0 from hx,sub_zero]
  obtain ⟨g,nz,eq⟩:=projected_kernel_wall Q P deficient
  let a:Row 2:=fun i=>g (i.castAdd 2)
  let b:Row 2:=fun i=>g (i.natAdd 2)
  let p:=rowCompose a A
  let q:Row n:= -rowCompose b B
  have sum (x):wt g (realRows Q x)=wt a (realRows A x)+wt b (realRows B x):=by
    rw [stacked,wt,Fin.sum_univ_add];simp only [Fin.append_left,Fin.append_right];rfl
  have neg (b:Row n) (x):wt (-b) x= -wt b x:=by simp [wt,←Finset.sum_neg_distrib]
  have same (x) (hx:x∈(realRows P).ker):wt p x=wt q x:=by
    dsimp only [p,q];rw [neg,rowCompose_wt,rowCompose_wt]
    exact eq_neg_of_add_eq_zero_left ((sum x).symm.trans (eq x hx))
  have an:a≠0:=by
    intro zero
    have bz (i:Fin 2):b i=0:=by
      obtain ⟨x,xv⟩:=kernel_switch B P bi ob (Pi.single i 1)
      have h:= (sum x.val).symm.trans (eq x x.2)
      rw [zero,show realRows B x.val=Pi.single i 1 from xv] at h
      have test:wt b (Pi.single i 1)=(b i:ℝ):=by simp [wt,Pi.single_apply,mul_ite]
      rw [test] at h
      simpa [wt] using h
    apply nz;funext i
    refine Fin.addCases (motive:=fun i=>g i=0) (fun i=>congrFun zero i) bz i
  obtain ⟨i,ni⟩:∃i,a i≠0:=by by_contra! h;exact an (funext h)
  obtain ⟨x,xx⟩:=kernel_switch A P ai oa (Pi.single i 1)
  have val:wt p x=(a i:ℝ):=by
    dsimp only [p];rw [rowCompose_wt,show realRows A x.val=Pi.single i 1 from xx]
    simp [wt,Pi.single_apply,mul_ite]
  refine ⟨p,q,?_,?_,lin_eq_of_real p q same, liftWeight x,?_,?_⟩
  · intro z hz;dsimp only [p];rw [compose_lin,show integralRows A z=0 from hz];simp [lin]
  · intro z hz;have zero:lin (rowCompose b B) z=0:=by rw [compose_lin,show integralRows B z=0 from hz];simp [lin]
    change lin (-rowCompose b B) z=0
    simpa [lin,←Finset.sum_neg_distrib] using congrArg Neg.neg zero
  · change integralRows P (liftWeight x)=0;rw [rows_lift,show realRows P x=0 from x.2];ext;simp [liftWeight]
  · rw [lin_liftWeight,val];exact_mod_cast ni

end EAC.ResultI.StrictCone
end
