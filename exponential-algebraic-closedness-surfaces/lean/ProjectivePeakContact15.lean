module
public import ProjectiveGaussContact15
@[expose] public section
noncomputable section
open Set IsLocalRing IsDiscreteValuationRing
namespace EAC.ResultI.Pivot15
open Weighted15 Return14 StrictInitial
variable {n m:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
private theorem map_row {R L:Type} [CommRing R] [CommRing L] (f:R→+*L) (r:Fin n→ℤ) (v:Fin n→R):
    f (∑j,(r j:R)*v j)=∑j,(r j:L)*f (v j):=by simp

/-- Run the physical two-rate construction at a genuine generic peak
divisor chosen directly from the ordinary initial component. The only
alternative is that every annihilating slow row is regular at this peak. -/
theorem original_peak_place (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0)
    (up:¬AtLeast V Prod.fst 3) (B:Fin m→Fin n→ℤ) (kill:∀i,∀z∈D,∑j,(B i j:ℂ)*z j=0):
    let X:Set (Vec (n+1)):=totalChart V a
    let A:=CoordRing X
    letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
    let N:=integralClosure A (FractionRing A)
    ∃Q:Ideal N,∃pr:Q.IsPrime,∃dvr:IsDiscreteValuationRing (Localization.AtPrime Q),
      let T:=Localization.AtPrime Q
      let s:=algebraMap A T (variableAt X 0)
      let u:=fun j:Fin n=>algebraMap A T (variableAt X j.succ)
      let row:=fun i=>∑j,(B i j:T)*u j
      Q.height=1 ∧ Q.comap (algebraMap A N)=RingHom.ker (restrictCoord (peak_geometry h a some).1).toRingHom ∧
      ∃l:ℕ,0<l ∧ addVal T s=l ∧ ∃b:Fin n,Transcendental ℂ (residue T (u b)/residue T (u a)) ∧
        ((∀i,s∣row i) ∨ Gauss.ScaledPlace u row a b s l):=by
  classical
  let X:Set (Vec (n+1)):=totalChart V a
  let A:=CoordRing X
  letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
  let N:=integralClosure A (FractionRing A)
  obtain ⟨Q,pr,dv,ht,over,unit,⟨b,bnz,tr⟩,l,lp,sl,_⟩:=original_peak_orders hv h a some
  letI:Q.IsPrime:=pr
  let T:=Localization.AtPrime Q
  letI:IsDiscreteValuationRing T:=dv
  let s:=algebraMap A T (variableAt X 0)
  let u (j:Fin n):=algebraMap A T (variableAt X j.succ)
  let row (i:Fin m):=∑j,(B i j:T)*u j
  obtain ⟨θ,te,ker⟩:=peak_residue Q
  have res (v:A):θ v=residue T (algebraMap A T v):=(te v).trans rfl
  obtain ⟨ι,inj,ev⟩:=tail_embedding (Y:=StrictInitial.chart D a) (peak_geometry h a some).1 θ (ker.trans over)
  have eu (j):ι (variableAt (StrictInitial.chart D a) j)=residue T (u j):=(ev j).trans (res _)
  have vanish (i:Fin m):residue T (row i)=0:=by
    exact (map_row (residue T) (B i) u).trans (by simpa only [←eu] using residue_kills (StrictInitial.chart D a) ι (B i) (fun z hz=>kill i z hz.1))
  exact ⟨Q,pr,dv,ht,over,l,lp,sl,b,tr,Gauss.place_or_regular u row a b s l (peak_degree hv h a some up Q pr) lp sl unit tr vanish⟩
end EAC.ResultI.Pivot15
end
