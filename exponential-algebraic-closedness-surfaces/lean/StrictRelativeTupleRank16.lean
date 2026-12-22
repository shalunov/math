module
public import StrictFastBlock16
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m d:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem joint_field_degree (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    (lo:AtLeast V (EAC.joint A) d)(hi:¬AtLeast V (EAC.joint A) (d+1)):
    Algebra.trdeg ℂ (slowField q A)=(d:Cardinal):=by
  have eq : (totalField q).val '' range (slowTuple q A) = ran q (EAC.joint A) := by
    rw [← range_comp]
    exact congrArg range (funext (slowTuple_val hq hc A))
  have rank := degree_eq_rank (K := totalField q) (range (slowTuple q A))
  have same : (geom (totalField q)).cRk (range (slowTuple q A)) =
      (geom K).cRk ((totalField q).val '' range (slowTuple q A)) := by
    let U := range (slowTuple q A)
    obtain ⟨B,hB⟩ := (geom (totalField q)).exists_isBasis U (by simp [geom,AlgebraicIndependent.matroid_e])
    obtain ⟨D,hD⟩ := (geom K).exists_isBasis ((totalField q).val '' U) (by simp [geom,AlgebraicIndependent.matroid_e])
    apply le_antisymm
    · let z : B → K := (totalField q).val ∘ ((↑) : B → totalField q)
      have hz : AlgebraicIndependent ℂ z := (show AlgebraicIndependent ℂ ((↑) : B → totalField q) from hB.indep).map' Subtype.val_injective
      have indep : (geom K).Indep (range z) := hz.to_subtype_range
      have hv := indep.cardinalMk_le_cRk_of_subset (show range z ⊆ (totalField q).val '' U by
        rintro _ ⟨b,rfl⟩; exact ⟨b.val,hB.subset b.property,rfl⟩)
      rwa [mk_range_eq _ hz.injective,hB.cardinalMk_eq_cRk] at hv
    · choose z hz he using fun d : D => hD.subset d.property
      have alg := (show AlgebraicIndependent ℂ ((↑) : D → K) from hD.indep)
      have hz' : AlgebraicIndependent ℂ z := AlgebraicIndependent.of_comp (totalField q).val (by
        simpa only [Function.comp_def,he] using alg)
      have indep : (geom (totalField q)).Indep (range z) := hz'.to_subtype_range
      have hv := indep.cardinalMk_le_cRk_of_subset (show range z ⊆ U by
        rintro _ ⟨d,rfl⟩; exact hz d)
      rwa [mk_range_eq _ hz'.injective,hD.cardinalMk_eq_cRk] at hv
  rw [rank,same,eq]
  exact le_antisymm (rank_bound hq hi) (by rw [ran_joint]; exact joint_low hc hq lo)


def noneRows (n:ℕ):Rows 0 n:=Fin.elim0
theorem empty_rank (hq:Generic V q)(surf:Surface V):
    Algebra.trdeg ℂ (slowField q (noneRows n))=2:=by
  have same {r:ℕ}:AtLeast V (EAC.joint (noneRows n)) r ↔ AtLeast V Prod.fst r:=by
    let e:(Fin n ⊕ Fin 0) ≃ Fin n:=(Equiv.sumEmpty (Fin n) (Fin 0))
    have eq (p:Point n)(j):EAC.joint (noneRows n) p j=p.1 (e j):=by cases j with | inl j=>rfl | inr j=>exact j.elim0
    constructor
    · rintro ⟨u,hu⟩;refine ⟨u.trans e.toEmbedding,?_⟩;simpa only [eq,Function.Embedding.trans_apply,Equiv.toEmbedding_apply] using hu
    · rintro ⟨u,hu⟩;refine ⟨u.trans e.symm.toEmbedding,?_⟩;simpa only [eq,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hu
  exact joint_field_degree hq surf.1.1 _ (same.mpr surf.2.2.1) (fun a=>surf.2.2.2 (same.mp a))

theorem joint_independent (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    (u:Fin d↪(Fin n⊕Fin k))(h:Dominant V (fun p i=>EAC.joint A p (u i))):
    AlgebraicIndependent ℂ (fun i=>q (fun p=>EAC.joint A p (u i))):=by
  apply indep_of_dominant h
  intro f hf he
  have reg (j:Fin n⊕Fin k):RegularFn (fun p=>EAC.joint A p j):=by
    cases j with
    | inl i=>exact ⟨_,_,Poly.x (.inl i),Poly.c 1, fun p _=>⟨one_ne_zero,mul_one _⟩⟩
    | inr i=>exact clear_pair A (Poly.x (.inr i))
  obtain ⟨g,r,hg,_,ha⟩:=regular_poly (F:=fun p i=>EAC.joint A p (u i)) (fun i=>reg _) hf
  have eq:=q_zero hq (f:=(fun p=>f (fun i=>EAC.joint A p (u i)))*(fun p=>r (coords p)))
    (g:=fun p=>g (coords p)) (fun p hp=>(ha p (hc.1 p hp)).2)
  rw [map_mul,he,zero_mul] at eq;intro p hp
  exact (mul_eq_zero.mp (((ha p (hc.1 p hp)).2).trans (hq.2 g hg eq.symm p hp))).resolve_right (ha p (hc.1 p hp)).1
end EAC.ResultI.Weighted15.Block16
end
