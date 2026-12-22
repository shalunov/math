module
public import StrictAdditiveEliminant16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

variable {W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}

def DefRows (W:Set (Point n))(X:Set (Vec n))(C:Rows m n):Prop:=
  0<m ∧ m<n ∧ Indep C ∧ Annihilates X C ∧ ¬CharDim W C m

theorem indep_mul_rows (C:Rows m n)(ci:Indep C)(U:Rows r m)(ui:LinearIndependent ℤ U.row):Indep (U*C):=by
  let J : Matrix (Fin r) (Fin m) ℂ:=fun i j=>algebraMap ℤ ℂ (U i j)
  have hUI : LinearIndependent ℂ (fun i=>algebraMap ℤ ℂ ∘ (fun j=>U i j)):=
    (linearIndependent_algebraMap_comp_iff (v:=fun i j=>U i j) (R:=ℤ) (S:=ℂ)).mpr ui
  have ui':Indep U:=LinearIndependent.mulVec_surjective (M:=J) hUI
  intro y;obtain ⟨v,hv⟩:=ui' y;obtain ⟨x,hx⟩:=ci v
  exact ⟨x,(add_comp U C x).trans ((congrArg _ hx).trans hv)⟩

theorem minimal_rows (M:FiberModel V R W)(bad:FiberDefect W X):
    ∃m,∃C:Rows m n,DefRows W X C ∧∀r, r < m → ∀D:Rows r n,¬DefRows W X D:=by
  classical
  let pred (m:ℕ):=∃C:Rows m n,DefRows W X C
  obtain ⟨k,hk,lt,A,ai,ann,_,nf⟩:=bad
  have ex:∃m,pred m:=⟨k,A,hk,lt,ai,ann,nf⟩
  obtain ⟨C,hc⟩:=Nat.find_spec ex
  exact ⟨Nat.find ex,C,hc,fun _ lt D hd=>Nat.find_min ex lt ⟨D,hd⟩⟩

theorem original_minimal_equation (hq:Generic V q)(sf:Surface V)(M:FiberModel V R W)(C:Rows m n)
    (defect:DefRows W X C)(minimal:∀r, r < m → ∀D:Rows r n,¬DefRows W X D):
    ∃F:LaurentRing (slowField q (noneRows n)) m,Prime F ∧
      (∀G,relativeEval hq sf.1.1 (noneRows n) C G=0 ↔ F∣G) ∧ FullQ (supportDirections F):=by
  obtain ⟨pos,lt,ind,hx,hn⟩:=defect
  have lo:= (M.ranks m C (m-1)).mp (M.defect m pos lt C ind)
  rw [show m-1+2=m+1 by omega] at lo
  have hi:=mt (M.ranks m C m).mpr hn
  obtain ⟨F,pf,ker⟩:=slow_equation hq sf C lo hi
  refine ⟨F,pf,ker,minimal_full hq sf C ?_ F pf.irreducible ((ker F).mpr (dvd_refl F))⟩
  intro r posr ltr U ui;apply (M.ranks r (U*C) r).mp;by_contra hn
  apply minimal r ltr (U*C)
  refine ⟨posr,lt_trans ltr lt,indep_mul_rows C ind U ui,?_,hn⟩
  intro x xs;rw [add_comp,hx x xs];funext i;simp [addMap,lin]

theorem choose_minimal_equation (hq:Generic V q)(sf:Surface V)(M:FiberModel V R W)(bad:FiberDefect W X):
    ∃m,∃C:Rows m n,DefRows W X C ∧∃F:LaurentRing (slowField q (noneRows n)) m,
      Prime F ∧ (∀G,relativeEval hq sf.1.1 (noneRows n) C G=0 ↔ F∣G) ∧ FullQ (supportDirections F):=by
  obtain ⟨m,C,h,minimal⟩:=minimal_rows M bad
  exact ⟨m,C,h,original_minimal_equation hq sf M C h minimal⟩
end EAC.ResultI.Weighted15.Block16
end
