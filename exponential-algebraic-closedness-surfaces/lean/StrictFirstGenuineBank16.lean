module
public import StrictFirstActualDet16
public import StrictFirstResidentHigh16
public import StrictFirstJointFormal16
public import StrictFirstCenterPairs16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Algebra Polynomial Matrix AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
section
variable {n k N:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
def PhysicalColumns (G H P:LaurentRing (Jfield V) k)(N:ℕ):Prop:=
  ∃off:Row k,∃X C:Fin N→LaurentRing (Jfield V) k,∃h:Ring w,h≠0 ∧∀j:Family w c,j.2.η 0 h≠0→
    (valOn w c B P j=ᶠ[𝓝[≠] (0:ℂ)] fun t=>Complex.exp (j.2.η t (regRow _ (rowBlock B off)))*actual (fun i=>valOn w c B (X i) j) t) ∧
    (valOn w c B G j 0=0→∀i,valOn w c B (X i) j 0=valOn w c B (C i) j 0*valOn w c B H j 0)
theorem physical_columns (sf:Surface V)(base:w.onBase)(δ:Derivation (pencilField (axes w) c) (Jfield V) (Jfield V))(unit:δ (axes w 2)=1)
    (G H P:LaurentRing (Jfield V) k){d N:ℕ}(b:ColumnBank δ (originalArg (addClosure V) B) G H d N P):PhysicalColumns w c B G H P N:=by
  obtain ⟨off,X,A,C,idn,det,_⟩:=b
  obtain ⟨h,hn,wr⟩:=finite_det sf w base c B δ unit P off X det
  let g:Ring w→+*(Jfield V):=(physicalMap (CoordRing (addClosure V))).toRingHom
  let form:(a:Jfield V)→Display (S:=Ring w) g a:=Qread w
  let engine:=@evaluated_columns n k V w inferInstance c (Jfield V) inferInstance g form (physicalMap_inj (CoordRing (addClosure V))) B G H (Fin N) inferInstance X A C
  obtain ⟨g₀,gn,cent⟩:=engine idn
  refine ⟨off,X,C,h*g₀,mul_ne_zero hn gn,?_⟩;intro j nz;rw [map_mul] at nz
  exact ⟨det_as_functions w c B P off X j (wr j (left_ne_zero_of_mul nz)),cent j (right_ne_zero_of_mul nz)⟩
end
variable {n k:ℕ}{V:Set (Point n)}
def AllFirst (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n):Prop:=
  (∀P:LaurentRing (Jfield V) k,P≠0→LargeJet w c B P) ∧
  ∀G H:LaurentRing (Jfield V) k,Irreducible G→¬G∣H→∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧
    (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧ PhysicalColumns w c B G H P N
theorem genuine_first_bank (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(B:Rows k n)(bi:Indep B):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃c:ℂ,AllFirst w c B:=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨c,sys⟩:=original_curve_system sf w base B bi
  have s:HasSystem (pencilField (axes w) c) (Jfield V) (axes w 2) (originalArg (addClosure V) B):=sys
  obtain ⟨δ,unit,rank,bank⟩:=s.joint
  have ok:=geometric_derivative sf w base c δ unit
  refine ⟨c,?_,?_⟩
  · intro P nz;obtain ⟨N,pos,J,m⟩:=rank P nz
    exact high_from_minor sf w base c B δ ok P pos J m
  · intro G H gi nd;obtain ⟨C,d₀,b⟩:=bank G H gi nd
    refine ⟨C,d₀,?_⟩;intro d hd;obtain ⟨N,pos,P,nz,wid,c₀⟩:=b d hd
    have signs:=c₀.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    exact ⟨N,pos,P,nz,fun μ hm=>⟨signs μ hm,wid μ hm⟩,physical_columns w c B sf base δ unit G H P c₀⟩
end EAC.ResultI.Weighted15.Leaf16.First
end

