module
public import WeightedLeafPaired16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
abbrev OldTest(k:ℕ):={b:(Σm:ℕ,Rows m k)//0<b.1 ∧ b.1≤k ∧ Indep b.2}
theorem simultaneous_old_fibres (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)
    (ai:Indep A)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {J:Type}[Countable J](Q:J→MvPolynomial (Signals n) ℂ)(non:∀i,aeval (values q) (Q i)≠0):
    ∃p∈V,(∀i,eval (signals p) (Q i)≠0) ∧
    ∀m (B:Rows m k),0<m→m≤k→Indep B→∀(L:Type)[Field L][Algebra ℂ L](φ:OldRing q A→ₐ[ℂ]L),
      (∀i,φ (oldPair q A B i)=algebraMap ℂ L (coords (pairMap (B*A) p) i))→
      trdeg ℂ (IntermediateField.adjoin ℂ (range (φ∘oldBase q A)))≤(k-m:ℕ):=by
  classical
  let I:=OldTest k
  letI (m:ℕ):Countable (Rows m k):=inferInstanceAs (Countable (Fin m→Fin k→ℤ))
  letI:Countable I:=inferInstanceAs (Countable (Subtype _))
  choose j G nz applyG using fun t:I=>paired_fibre_open hq sf st A ai kn lo hi t.val.2 t.property.2.2 t.property.1 t.property.2.1
  let ix(t:I):=labels A ∘ oldIndices A t.val.2 ∘ (j t)
  let P(t:I):=rename (ix t) (G t)
  have gn(t:I):aeval (values q) (P t)≠0:=by
    intro van
    let φ:OldRing q A→ₐ[ℂ]K:=(oldFieldIn q A).comp (OldRing q A).val
    have inj:Function.Injective φ:=(oldFieldIn q A).injective.comp Subtype.val_injective
    apply nz t
    apply inj
    rw [comp_aeval_apply,map_zero]
    rw [show P t=rename (ix t) (G t) from rfl,aeval_rename] at van
    have e:(fun i=>φ ((oldPair q A t.val.2∘(j t)) i))=(values q∘ix t):=funext fun i=>read_exact sf.1.1 hq A _
    exact e ▸ van
  obtain ⟨p,hp,go⟩:=countable_generic_signal_open sf.1.1 hq (Sum.elim Q P)
    (fun i=>by rcases i with a|t
               · exact non a
               · exact gn t)
  refine ⟨p,hp,fun i=>go (.inl i),?_⟩
  intro m B mp mk bi L _ _ φ fix
  let t:I:=⟨⟨m,B⟩,mp,mk,bi⟩
  apply applyG t (coords (pairMap (B*A) p)) _ L φ fix
  have yes:=go (.inr t)
  change eval (signals p) (rename (ix t) (G t))≠0 at yes
  rw [reindex_C] at yes
  have e:(signals p∘ix t)=coords (pairMap (B*A) p)∘(j t):=funext fun i=>old_pair_exact A B p _
  rwa [e] at yes
end EAC.ResultI.Weighted15.Leaf16
end
