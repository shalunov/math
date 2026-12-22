module
public import StrictRationalPoint15
public import StrictProfileGap15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP
variable {n:ℕ} {I:Type} [Fintype I]
/-- For a moving weight in a fixed closed cell, simultaneously realize all
surviving ties and all strict losses, and produce a SINGLE residual translation
realizing the finite score offsets. The translation comes from closedness of a
finite-dimensional joint linear image, so no subsequence extraction is needed. -/
theorem matched_weights (P:Tropical.Cell (Space n)) (v:ℝ→Space n) (mem:∀ᶠt in atTop,v t∈P.carrier)
    (D:I→Space n→L[ℝ]ℝ) (c:I→ℝ) (surv:I→Prop) (a:I→ℝ)
    (bounded:∀i,surv i→Tendsto (fun t=>Real.log t*(D i (v t)-c i)) atTop (𝓝 (a i)))
    (lost:∀i,¬surv i→Tendsto (fun t=>Real.log t*(D i (v t)-c i)) atTop atTop):
    ∃z∈P.carrier, (∀i,surv i→D i z=c i) ∧ (∀i,¬surv i→c i<D i z) ∧
        ∃δ:Space n,∀i,surv i→D i δ=a i:=by
  classical
  let S:Type:={i:I//surv i}
  let e:Fin (Fintype.card S)≃S:=(Fintype.equivFin S).symm
  let A:Space n→L[ℝ]Space (Fintype.card S):=ContinuousLinearMap.pi fun j=>D (e j).val
  let bias:Space (Fintype.card S):=fun j=>c (e j).val
  let target:Space (Fintype.card S):=fun j=>a (e j).val
  have lim:Tendsto (fun t:ℝ=>Real.log t • (A (v t)-bias)) atTop (𝓝 target):=
    tendsto_pi_nhds.mpr fun j=>bounded (e j).val (e j).property
  have small:∀ᶠ t:ℝ in atTop,‖Real.log t • (A (v t)-bias)‖≤‖target‖+1:=
    (lim.norm.eventually (gt_mem_nhds (show ‖target‖<‖target‖+1 by linarith))).mono fun _ h=>le_of_lt h
  let T:Type:={i:I//¬surv i}
  obtain ⟨z,inP,eq,strict⟩:=tied_losses P A bias v mem small (fun i:T=>D i.val) (fun i=>c i.val) (fun i=>lost _ i.property)
  have tie (i:I) (h:surv i):D i z=c i:=by
    have out:=congrFun eq (e.symm ⟨i,h⟩)
    simpa [A,bias] using out
  refine ⟨z,inP,tie,fun i hi=>strict ⟨i,hi⟩,?_⟩
  have closed:IsClosed (Set.range A):=by exact A.toLinearMap.range.closed_of_finiteDimensional
  have ht:target ∈ Set.range A:=closed.mem_of_tendsto lim (.of_forall fun t=>⟨Real.log t • (v t-z),by rw [map_smul,map_sub,eq]⟩)
  obtain ⟨δ,δeq⟩:=ht
  refine ⟨δ,fun i hi=>?_⟩
  have out:=congrFun δeq (e.symm ⟨i,hi⟩)
  simpa [A,target] using out

def qaxis (q:Fin n→ℚ) (x:Space n):ℝ:=∑i,(q i:ℝ)*x i
def qrow (q:Fin n→ℚ):Space n→L[ℝ]ℝ:=∑i,(q i:ℝ) • ContinuousLinearMap.proj (R:=ℝ) i
@[simp] theorem qrow_apply (q:Fin n→ℚ) (x:Space n):qrow q x=qaxis q x:=by simp [qrow,qaxis]
/-- Rationality belongs to the actual defining inequalities of the cell, not
to the representation of a general real Tropical.Cell. -/
def rationalCell (P:Tropical.Cell (Space n)):Prop:=∃ m:ℕ, ∃H:Fin m→Fin n→ℚ,∃b:Fin m→ℚ,
    ∀x,x∈P.carrier ↔ ∀i,qaxis (H i) x≤b i
theorem rational_matched (P:Tropical.Cell (Space n)) (rQ:rationalCell P) (M:I→Fin n→ℚ)
    (c:I→ℚ) (surv:I→Prop) (z:Space n) (mem:z∈P.carrier)
    (tie:∀i,surv i→qaxis (M i) z=c i) (lost:∀i,¬surv i→(c i:ℝ)<qaxis (M i) z):
    ∃w:Fin n→ℚ,(fun i=>(w i:ℝ))∈P.carrier ∧(∀i,surv i→∑j,M i j*w j=c i) ∧ (∀i,¬surv i→c i<∑j,M i j*w j):=by
  classical
  obtain ⟨m,H,b,rep⟩:=rQ
  obtain ⟨r,_,ok⟩:=rational_affine_signs (Sum.elim H M) (Sum.elim b c) z
  obtain ⟨k,all⟩:=ok.exists
  refine ⟨r k,(rep _).2 (fun i=>?_),fun i hi=>?_,fun i hi=>?_⟩
  · have h:=all (.inl i)
    have l:=(rep _).1 mem i
    simp only [Sum.elim_inl] at h
    have ll:(∑j,H i j*r k j) ≤ b i:=by
      rcases lt_or_eq_of_le l with l|l
      · exact le_of_lt (sub_neg.mp (h.1.mpr (sub_neg.mpr l)))
      · exact le_of_eq (sub_eq_zero.mp (h.2.mpr (sub_eq_zero.mpr l)))
    change (∑j,(H i j:ℝ)*(r k j:ℝ))≤(b i:ℝ)
    exact_mod_cast ll
  · have h:=all (.inr i)
    exact sub_eq_zero.mp (h.2.mpr (sub_eq_zero.mpr (tie i hi)))
  · have h:=all (.inr i)
    have nz:=lost i hi
    have nn:¬((∑j,M i j*r k j)-c i<0):=fun hn=>not_lt_of_gt nz (sub_neg.mp (h.1.mp hn))
    have ne:¬((∑j,M i j*r k j)-c i=0):=fun hn=>ne_of_gt nz (sub_eq_zero.mp (h.2.mp hn))
    exact sub_pos.mp (lt_of_le_of_ne (le_of_not_gt nn) (Ne.symm ne))
end EAC.ResultI.Phase15
end
