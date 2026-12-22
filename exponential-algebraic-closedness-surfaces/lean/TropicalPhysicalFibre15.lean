module
public import TropicalSpecialization15
@[expose] public section
noncomputable section
open Set Matrix MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Path.Relative
variable {n k:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}
 {q:(Point n→ℂ)→ₐ[ℂ] K}

def genericCharacter (hc:ClosedG W) (hq:Generic W q) : CharacterValue K n :=
  rowEvaluation (fun i=>q (fun p=>p.2 i))
    (fun i=>generic_nonzero hq (fun p hp=>hc.1 p hp i))

theorem genericCharacter_val (hc:ClosedG W) (hq:Generic W q) (a:Row n) :
    (genericCharacter hc hq).val a = values q (character a) :=
  (generic_row hq (fun i p=>p.2 i) (fun i p hp=>hc.1 p hp i) a).symm

def TropVia {L F:Type} [Field L] [Field F] (e:L→+*F) (t:CharacterValue F n) :=
  @TropAt n F _ L _ e.toAlgebra t

theorem tropVia_range_le {L M F:Type} [Field L] [Field M] [Field F]
    (e:L→+*F) (g:M→+*F) (sub:e.range≤g.range) (t:CharacterValue F n) :
    TropVia g t ⊆ TropVia e t := by
  intro w hw m a ia c nc van
  choose u hu using fun i=>sub (show e (c i)∈e.range from ⟨_,rfl⟩)
  have nz (i):u i≠0:=by intro h;exact nc i (e.injective (by rw [←hu,h,map_zero,map_zero]))
  apply hw m a ia u nz
  change ∑i,g (u i)*t.val (a i)=0
  change (∑ i,e (c i)*t.val (a i))=0 at van
  simpa only [hu] using van

theorem specialized_trop_eq (hc:ClosedG W) (hq:Generic W q) (e:ℂ→+*K)
    (ha:Agree signals W (values q) e) :
    Trop (specialized W e (values q))=TropVia e (genericCharacter hc hq) := by
  let t:=genericCharacter hc hq
  have rel (m) (a:Fin m→Row n) (c:Fin m→ℂ) :
      (∑i,e (c i)*t.val (a i))=0 ↔ ∀p∈specialized W e (values q),∑i,c i*chi (a i) p.2=0 := by
    let f : MvPolynomial (Fin m) ℂ := ∑i,C (c i)*X i
    have he:=specialize_zero hc ha (character∘a) f
    simpa [t,genericCharacter_val,f,Function.comp_def,signals,character] using he
  ext w
  exact ⟨fun hw m a ia c nc vv=>hw m a ia c nc ((rel m a c).mp vv),
         fun hw m a ia c nc vv=>hw m a ia c nc ((rel m a c).mpr vv)⟩

/-- One actual irreducible closed complex locus in one common character
fibre has EXACTLY the full generic relative tropicalization over the
(non-algebraically-closed) parameter function field. -/
theorem generic_character_fibre [IsAlgClosed K] (hc:ClosedG W) (hq:Generic W q)
    (P:Rows k n) (dom:Dominant W (fun p=>monMap P p.2)) :
    let t:=genericCharacter hc hq
    let A:=IntermediateField.adjoin ℂ (range (fun i=>t.val (P i)))
    ∃ (Z:Set (Point n)) (b:Vec k), ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
       (∀p∈Z,monMap P p.2=b) ∧ Trop Z=TropAt A t := by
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
  obtain ⟨e,fix,rangeE⟩:=generic_constant_field D dc vi
  have agree:=good e fix
  let Z:=specialized W e (values q)
  have eqR (x:K) : x∈e.range ↔ x∈B := by simpa [A,B,closure_eq_field] using rangeE x
  have valR (i:Fin k):v i∈e.range:=(rangeE _).mpr ((geom K).subset_closure _ (by simp [geom]) (mem_range_self i))
  choose b hb using valR
  refine ⟨Z,b,specialized_closed hc _ _,specialized_irred hc agree,fun _ hp=>hp.1,?_,?_⟩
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

end EAC.ResultI.StrictCone
end
