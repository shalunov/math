module
public import StrictFirstCountableSlopes16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open Set Algebra Cardinal Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows
variable {n k:ℕ}{V:Set (Point n)}
theorem first_cut_all (sf:Surface V)(w:WeightedContact V)(base:w.onBase):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let T:=IntermediateField.adjoin ℂ {v 0}
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,let z:=v 1+algebraMap ℂ (TF A) c*v 2
      ∀r:Row n,r≠0→Transcendental (algebraicClosure (IntermediateField.adjoin T {z}) (TF A))
          (algebraMap (CF A) (TF A) (rowVal S r)):=by
  classical
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  let I:Type:={r:Row n // r≠0}
  let g(r:I):=rowVal S r.val
  let x(r:I):=algebraMap (CF A) (TF A) (g r)
  have ind:AlgebraicIndependent ℂ v:=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have fr(r:I):Transcendental ℂ (g r):=original_row_trans sf r.val r.property
  have cl(r:I):Transcendental (IntermediateField.adjoin ℂ {x r}) (v 0):=
    clock_trans_over_row (g r) (fr r) _ (physical_clock A)
  have := Complex.ofReal_injective.uncountable
  obtain ⟨bad,ct,f⟩:=clock_bad v ind x (fun r=>(transcendental_algebraMap_iff (algebraMap (CF A) (TF A)).injective).mpr (fr r)) cl
  exact ⟨bad,ct,fun c hc r nz=>f c hc ⟨r,nz⟩⟩
theorem curve_system_all (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(B:Rows k n)(bi:Indep B):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let T:=IntermediateField.adjoin ℂ {v 0}
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,let z:=v 1+algebraMap ℂ (TF A) c*v 2
      let F:=algebraicClosure (IntermediateField.adjoin T {z}) (TF A)
      let arg:Row k→+TF A:=(sliceRow S).comp (rowBlock B)
      HasSystem F (TF A) (v 2) arg:=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  let T:=IntermediateField.adjoin ℂ {v 0}
  obtain ⟨bad,cnt,cut⟩:=first_cut_all sf w base
  refine ⟨bad,cnt,?_⟩;intro c gc
  have fr:=cut c gc
  let z:=v 1+algebraMap ℂ (TF A) c*v 2
  let C:=algebraicClosure (IntermediateField.adjoin T {z}) (TF A)
  have ind:AlgebraicIndependent ℂ v:=(physical_parameters_free sf w base).map' (f:=physicalMap A) (physicalMap_inj A)
  have deg:trdeg ℂ A≤2:=by simpa using coordinate_degree S (Pivot15.additive_prime sf.1.2.1) (Pivot15.additive_upper sf.2.2.2)
  have cap:trdeg ℂ (TF A)≤3:=by rw [time_degree];exact (add_le_add_left deg 1).trans (by norm_num)
  have degree:=residual_one v ind cap c
  have tr:=pencil_parameter (fun i:Fin 2=>v i.succ) (parameters_over_clock v ind) (algebraMap ℂ T c)
  letI:CharZero (TF A):=charZero_of_injective_algebraMap (algebraMap ℂ (TF A)).injective
  apply curve_system (F:=C) (v 2) tr degree.le (relative_closed _ _) ((sliceRow S).comp (rowBlock B))
  intro i nz;exact fr (rowBlock B i) (rowBlock_nz B bi i nz)
theorem all_slices (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(B:Rows k n)(bi:Indep B):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,AllFirst w c B:=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨bad,ct,systems⟩:=curve_system_all sf w base B bi
  refine ⟨bad,ct,?_⟩;intro c good
  have sys:=systems c good
  have s:HasSystem (pencilField (axes w) c) (Jfield V) (axes w 2) (originalArg (addClosure V) B):=sys
  obtain ⟨δ,unit,rank,bank⟩:=s.joint
  have ok:=geometric_derivative sf w base c δ unit
  constructor
  · intro P nz;obtain ⟨N,pos,J,m⟩:=rank P nz
    exact high_from_minor sf w base c B δ ok P pos J m
  · intro G H gi nd;obtain ⟨C,d₀,b⟩:=bank G H gi nd
    refine ⟨C,d₀,?_⟩;intro d hd;obtain ⟨N,pos,P,nz,wid,c₀⟩:=b d hd
    have signs:=c₀.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    exact ⟨N,pos,P,nz,fun μ hm=>⟨signs μ hm,wid μ hm⟩,physical_columns w c B sf base δ unit G H P c₀⟩
end EAC.ResultI.Weighted15.Leaf16.First
end
