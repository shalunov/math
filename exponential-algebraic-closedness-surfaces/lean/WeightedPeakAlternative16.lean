module
public import ProjectiveEndsFiniteSlow16
public import WeightedPositiveContact16
public import ProjectivePeakContact15
public import ProjectivePeakCoordinates15
@[expose] public section
noncomputable section
open Set Algebra Cardinal IsLocalRing IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.Pivot15
open Weighted15 Weighted15.Block16 Weighted15.BiProjective16 Ends Return14 Gauss StrictInitial Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m:ℕ} {V W:Set (Point n)} {X:Set (Vec n)} {R:Point n→Prop}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
private theorem map_iline {A F:Type} [CommRing A] [CommRing F](g:A→+*F)(r:Fin n→ℤ)(v:Fin n→A):
   g (∑j,(r j:A)*v j)=∑j,(r j:F)*g (v j):=by simp
set_option maxHeartbeats 800000
theorem original_peak_or_finite (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (h:InitialComponent V X)(a:Fin n)(live:∃x∈X,x a≠0)
    (B:Rows m n)(bs:Sat B)(fd:DefRows W X B)(mini:∀r, r < m → ∀C:Rows r n,¬DefRows W X C):
    (∃h:WeightedContact V,h.onBase) ∨ (atInfinity (addClosure V) (graphPoint B)\slowInfinity n m).Nonempty:=by
  let Y:Set (Vec (n+1)):=totalChart V a;let A:=CoordRing Y
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (physical_prime sf.1.2.1 h a live).1
  let N:=integralClosure A (FractionRing A)
  letI:Algebra.FiniteType ℂ N:=normalized_finiteType (R:=A)
  let ι:A→ₐ[ℂ]N:=normInclude (K:=ℂ)
  let y:=ι∘variableAt Y
  obtain ⟨Q,pr,dv,ht,over,unit,⟨b,bnz,tr⟩,l,lp,sl,_⟩:=original_peak_orders sf.1.2.1 h a live
  letI:Q.IsPrime:=pr;let T:=Localization.AtPrime Q;letI:IsDiscreteValuationRing T:=dv
  let s:=algebraMap A T (variableAt Y 0)
  let u (j:Fin n):=algebraMap A T (variableAt Y j.succ)
  let row (i:Fin m):=∑j,(B i j:T)*u j
  have ys (i):algebraMap N T (y i)=algebraMap A T (variableAt Y i):=rfl
  by_cases regular:∀i,s∣row i
  · right
    have val (τ:N→ₐ[ℂ]ℂ):τ∘y∈Y:=coord_place_actual Y (physical_prime sf.1.2.1 h a live).1 (τ.comp ι)
    have un:y a.succ=1:=by change ι (variableAt Y a.succ)=_;rw [total_unit h a live,map_one]
    have hold:y 0∈Q:=by
      change variableAt Y 0∈Q.comap (algebraMap A N);rw [over]
      change restrictCoord _ (variableAt Y 0)=0
      apply points_separate;intro p hp
      exact (atPoint_var _ _ _ _).trans ((peak_geometry h a live).2.2.1 p hp)
    have nz:y 0≠0:=fun e=>val_ne_zero sl ((ys 0).symm.trans ((congrArg (algebraMap N T) e).trans (map_zero _)))
    apply regular_finite_slow a B y val un Q hold nz
    intro i;obtain ⟨c,cc⟩:=regular i
    refine ⟨c,?_⟩
    calc
      c * algebraMap N T (y 0)=row i:=(mul_comm ..).trans cc.symm
      _ = _ := (map_iline (A:=N) (F:=T) (algebraMap N T) (B i) (fun j=>y j.succ)).symm
  left
  obtain ⟨θ,te,ker⟩:=peak_residue Q
  have res (v:A):θ v=IsLocalRing.residue T (algebraMap A T v):=(te v).trans rfl
  obtain ⟨iota,inj,ev⟩:=tail_embedding (Y:=StrictInitial.chart X a) (peak_geometry h a live).1 θ (ker.trans over)
  have eu (j):iota (variableAt (StrictInitial.chart X a) j)=IsLocalRing.residue T (u j):=(ev j).trans (res _)
  have van (i:Fin m):IsLocalRing.residue T (row i)=0:=by
    rw [show row i=∑j,(B i j:T)*u j from rfl,map_iline (IsLocalRing.residue T)]
    simpa only [←eu] using residue_kills (StrictInitial.chart X a) iota (B i) (fun z hz=>congrFun (fd.2.2.2.1 z hz.1) i)
  obtain ⟨f,fi,read⟩:=source_in_peak sf.1.2.1 h a live Q pr
  exact peak_positive_case hq sf st M B bs fd mini f fi (peak_degree sf.1.2.1 h a live sf.2.2.2 Q pr)
    s u read a b unit tr l lp sl van regular
end EAC.ResultI.Pivot15
end
