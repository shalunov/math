module
public import WeightedLeafOldRing16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative
variable {n k m:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def oldBase (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Fin (n+k)):OldRing q A:=
  oldSlot q A (.inl (finSumFinEquiv.symm i))
def oldPair (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(B:Rows m k)(i:Coord m):OldRing q A:=
  oldSlot q A (oldIndices A B i)
theorem old_independent (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows m k)
    {l:ℕ}(j:Fin l↪Coord m)(dom:Dominant V (fun p i=>coords (pairMap (B*A) p) (j i))):
    AlgebraicIndependent ℂ (oldPair q A B ∘ j):=by
  let φ:OldRing q A→ₐ[ℂ]K:=(oldFieldIn q A).comp (OldRing q A).val
  have ind:AlgebraicIndependent ℂ (fun i=>q (fun p=>coords (pairMap (B*A) p) (j i))):=
    indep_of_dominant dom (fun f hf=>q_project hc hq (B*A) (hf.comp (fun a i=>a (j i)) (fun _=>Poly.x _)))
  apply AlgebraicIndependent.of_comp φ
  convert ind using 1
  funext i
  change oldFieldIn q A (reads q A (oldIndices A B (j i)))=_
  rw [read_exact hc hq];exact congrArg q (funext fun p=>old_pair_exact A B p (j i))

/-- The old variety satisfies the precise surplus for every proper
earlier paired projection. At nonvanishing of the computed image polynomial
the entire fixed-pair fibre, including singular branches, has dimension ≤k−m. -/
theorem paired_fibre_open (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)
    (ai:Indep A)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (B:Rows m k)(bi:Indep B)(mp:0<m)(mk:m≤k):
    ∃j:Fin (m+1)↪Coord m,∃G:MvPolynomial (Fin (m+1)) ℂ,
      aeval (oldPair q A B∘j) G≠0 ∧
      ∀u:Coord m→ℂ,eval (u∘j) G≠0→∀(L:Type)[Field L][Algebra ℂ L](φ:OldRing q A→ₐ[ℂ]L),
      (∀i,φ (oldPair q A B i)=algebraMap ℂ L (u i))→
      trdeg ℂ (IntermediateField.adjoin ℂ (range (φ∘oldBase q A)))≤(k-m:ℕ):=by
  have bai:Indep (B*A):=by
    intro y;obtain ⟨z,ez⟩:=bi y;obtain ⟨x,ex⟩:=ai z
    exact ⟨x,by rw [add_comp,ex,ez]⟩
  obtain ⟨j,dom⟩:=st.2 m mp (lt_of_le_of_lt mk kn) (B*A) bai
  have ind:=old_independent hq sf.1.1 A B j dom
  have cap:trdeg ℂ (OldRing q A)≤(k+1:ℕ):=(trdeg_le_of_injective (OldRing q A).val Subtype.val_injective).trans
    (slowField_degree hq sf.1.1 A lo hi).le
  obtain ⟨G,nz,applyG⟩:=whole_fiber_guard _ (oldBase q A) ind cap
  refine ⟨j,G,nz,?_⟩;intro u gu L _ _ φ fix
  simpa only [Nat.add_sub_add_right] using applyG (u∘j) gu L φ (fun i=>fix (j i))
end EAC.ResultI.Weighted15.Leaf16
end
