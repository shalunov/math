module
public import TropicalPhysicalFibre15
public import StrictTranslatedValuedCone16
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI
def coeffSet {I:Type} (G:Set (MvPolynomial I ℂ)):Set ℂ:=⋃P∈G,P.coeff '' (P.support:Set _)
theorem coeffSet_countable {I:Type} {G:Set (MvPolynomial I ℂ)} (cg:G.Countable):(coeffSet G).Countable:=
  cg.biUnion (fun P _=>((Finset.finite_toSet P.support).image P.coeff).countable)
theorem mem_coeffSet {I:Type} {G:Set (MvPolynomial I ℂ)} {P:MvPolynomial I ℂ} (hp:P∈G) {j} (hj:j∈P.support):P.coeff j∈coeffSet G:=
  mem_iUnion₂.mpr ⟨P,hp,mem_image_of_mem _ hj⟩
def PreservesOpen {n:ℕ} (G:Set (MvPolynomial (Coord n) ℂ)) (V W:Set (Point n)):Prop:=
  ∀P∈G,(∃p∈V,eval (coords p) P≠0)→∃p∈W,eval (coords p) P≠0
variable {n k:ℕ} {V W:Set (Point n)} {R:Point n→Prop}
theorem fiber_model_preserve (s : Surface V) (hr : SelectorRanks V) (req : Request V R)
    (G:Set (MvPolynomial (Coord n) ℂ)) (cg:G.Countable) :
    ∃W,FiberModel V R W ∧ PreservesOpen G V W := by
  obtain ⟨f,hf,hp,hR⟩ := principal req s.1
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hp
  apply with_generic s.1.2.1
  intro K _ _ _ q hq
  obtain ⟨a,hi,hs,ht⟩ := base_pair s hq
  obtain ⟨D,hD,hg⟩ := record_equations hq signals
  let T:=coeffSet G
  obtain ⟨e,he,hcl⟩ := move_pair _ ((hD.union ((Finset.finite_toSet P.support).image P.coeff).countable).union (coeffSet_countable cg)) hi
  have first (u:ℂ) (hu:u∈D ∪ P.coeff '' (P.support:Set _)):=he u (Or.inl hu)
  have ha : Agree signals V (values q) e := hg e (fun c hc => first c (Or.inl hc))
  have hsub : specialized V e (values q) ⊆ V := fun _ h => h.1
  have hdim {k} (A : Rows k n) := specialized_dimension s.1.1 hq ha hi hs ht hcl A
  have heq : (geom K).closure (range a) = (geom K).closure (ran q Prod.fst) :=
    le_antisymm ((geom K).closure_mono hs) (((geom K).closure_mono ht).trans
      ((geom K).closure_closure _).le)
  refine ⟨_,?_,fun Q hQ qual=>retain_open s.1.1 hq Q qual ha (fun j hj=>he _ (Or.inr (mem_coeffSet hQ hj)))⟩
  refine ⟨⟨K,inferInstance,inferInstance,inferInstance,q,e,hq,fun x => by rw [← heq]; exact hcl x,ha,rfl⟩,hsub,specialized_closed s.1.1 _ _,specialized_irred s.1.1 ha,?_,?_,fun _ => hdim,?_,?_⟩
  · have hw (j : Fin n) : ∃ c, e c = q (fun p => p.1 j) :=
      (hcl _).mpr (ht (mem_range_self j))
    choose x hx using hw
    refine ⟨x,fun p hp => funext fun j => ?_⟩
    have hz := hp.2 (X (raw (.inl j)) - C (x j)) (by
      rw [map_sub,eval₂Hom_X',eval₂Hom_C,hx]; exact sub_self _)
    rw [map_sub,eval_X,eval_C,sub_eq_zero] at hz
    exact hz
  · refine ⟨f,hf,?_,fun p h => hR p (hsub h)⟩
    simp_rw [hP]
    exact retain_open s.1.1 hq P hp ha (fun j hj => first _ (Or.inr (mem_image_of_mem _ hj)))
  · obtain ⟨u,_⟩ := s.2.2.1
    have hn : 2 ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
    have h := hdim (1 : Rows n n)
    have h1 : joint (1 : Rows n n) = coords := by funext p; simp [joint,coords]
    simp only [h1,mon_one] at h
    refine ⟨(h _).mpr ?_,fun hh => s.2.1.2 ?_⟩
    · rw [Nat.sub_add_cancel hn]
      exact s.2.1.1
    · have ht' := (h _).mp hh
      rw [show n-2+1+2=n+1 by omega] at ht'
      exact ht'
  · intro k hk hkn A hA
    apply (hdim A _).mpr
    rw [show k-1+2=k+1 by omega]
    exact hr k hk hkn A hA

namespace StrictCone
open Count.HP.Path.Relative
variable {K:Type} [Field K] [Algebra ℂ K] {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem generic_character_fibre_preserve [IsAlgClosed K] (hc:ClosedG W) (hq:Generic W q)
    (P:Rows k n) (dom:Dominant W (fun p=>monMap P p.2))
    (G:Set (MvPolynomial (Coord n) ℂ)) (cg:G.Countable) :
    let t:=genericCharacter hc hq
    let A:=IntermediateField.adjoin ℂ (range (fun i=>t.val (P i)))
    ∃ (Z:Set (Point n)) (b:Vec k), ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
       (∀p∈Z,monMap P p.2=b) ∧ Trop Z=TropAt A t ∧ PreservesOpen G W Z := by
  classical
  let t:=genericCharacter hc hq
  let v (i:Fin k):=t.val (P i)
  let A:=IntermediateField.adjoin ℂ (range v)
  let B:=algebraicClosure A K
  have vi:AlgebraicIndependent ℂ v:=by
    have eq:v=(fun i=>q (fun p=>monMap P p.2 i)):=funext fun i=>genericCharacter_val hc hq _
    rw [eq]
    exact indep_of_dominant dom (fun _ hf=>q_project hc hq P
      (hf.comp (fun (x:Coord k→ℂ) i=>x (.inr i)) (fun _=>Poly.x _)))
  obtain ⟨D,dc,good⟩:=record_equations hq signals
  obtain ⟨e,fix,rangeE⟩:=generic_constant_field (D∪coeffSet G) (dc.union (coeffSet_countable cg)) vi
  have agree:=good e (fun c hc=>fix c (Or.inl hc))
  let Z:=specialized W e (values q)
  have eqR (x:K) : x∈e.range ↔ x∈B := by simpa [A,B,closure_eq_field] using rangeE x
  have valR (i:Fin k):v i∈e.range:=(rangeE _).mpr ((geom K).subset_closure _ (by simp [geom]) (mem_range_self i))
  choose b hb using valR
  refine ⟨Z,b,specialized_closed hc _ _,specialized_irred hc agree,fun _ hp=>hp.1,?_,?_,fun Q hQ hit=>retain_open hc hq Q hit agree (fun j hj=>fix _ (Or.inr (mem_coeffSet hQ hj)))⟩
  · intro p pp;funext i
    have vanish := (specialize_zero hc agree (fun _:Fin 1=>character (P i))
      (X 0-C (b i))).mp (by
        simp only [map_sub,eval₂Hom_X',Function.comp_apply,eval₂Hom_C]
        exact sub_eq_zero.mpr ((genericCharacter_val hc hq _).symm.trans (hb i).symm))
    change chi (P i) p.2=b i
    exact sub_eq_zero.mp (show chi (P i) p.2-b i=0 from
      by simpa [signals,character] using vanish p pp)
  · change Trop Z=TropAt A t
    rw [specialized_trop_eq hc hq e agree]
    have same : TropVia e t=TropAt B t:=by
      apply Subset.antisymm
      · apply tropVia_range_le (algebraMap B K) e _ t
        rintro _ ⟨z,rfl⟩; exact (eqR _).mpr z.2
      · apply tropVia_range_le e (algebraMap B K) _ t
        intro z hz;exact ⟨⟨z,(eqR _).mp hz⟩,rfl⟩
    exact same.trans (tropAt_algebraic_constants B inferInstance t)

end StrictCone
end EAC.ResultI
end

