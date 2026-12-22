module
public import ProjectivePeakNormalization15
public import WeightedComplexComponent15
public import StrictIncidenceRays14
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial Weighted15
variable {n:ℕ}
def restrictCoord {X Y:Set (Vec n)} (sub:Y⊆X):CoordRing X→ₐ[ℂ]CoordRing Y :=
  Ideal.Quotient.liftₐ (coordIdeal X) (Ideal.Quotient.mkₐ ℂ (coordIdeal Y))
    (fun f h=>Ideal.Quotient.eq_zero_iff_mem.mpr fun x hx=>h x (sub hx))
theorem restriction_var {X Y:Set (Vec n)} (sub:Y⊆X) (i:Fin n):
    restrictCoord sub (variableAt X i)=variableAt Y i:=rfl
theorem restriction_eval {X Y:Set (Vec n)} (sub:Y⊆X) (y:Vec n) (hy:y∈Y) (u:CoordRing X):
   atPoint Y y hy (restrictCoord sub u)=atPoint X y (sub hy) u:=by
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective u;rfl
def spatial {X:Set (Vec n)} (Q:Ideal (CoordRing X)):Set (Vec n) :=
   (fun τ:Places (CoordRing X)=>fun j=>τ (variableAt X j)) '' placeVariety Q
theorem coord_ev {X:Set (Vec n)} (τ:Places (CoordRing X)) (p:MvPolynomial (Fin n) ℂ):
    τ (Ideal.Quotient.mk _ p)=eval (fun j=>τ (variableAt X j)) p:=by
  have e:τ.comp (Ideal.Quotient.mkₐ ℂ (coordIdeal X))=aeval (fun j=>τ (variableAt X j)):=by
    ext j;simp [variableAt]
  exact DFunLike.congr_fun e p
theorem section_minimal {X Y:Set (Vec n)} (px:ClosedPrime X) (py:ClosedPrime Y) (sub:Y⊆X)
    (i:Fin n) (zero:∀y∈Y,y i=0)
    (maxim:∀Z,Y⊆Z→Z⊆{z∈X|z i=0}→ClosedPrime Z→Z=Y) :
    RingHom.ker (restrictCoord sub).toRingHom ∈(Ideal.span {variableAt X i}).minimalPrimes:=by
  classical
  letI:(coordIdeal Y).IsPrime:=coordPrime Y py
  letI:Algebra.FiniteType ℂ (CoordRing X):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal X)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let T:=restrictCoord sub
  let P:=RingHom.ker T.toRingHom
  have ker (u:CoordRing X):u∈P ↔ ∀y,∀hy:y∈Y,atPoint X y (sub hy) u=0:=by
    constructor
    · intro h y hy;rw [←restriction_eval,show restrictCoord sub u=0 from h,map_zero]
    intro h;apply points_separate;intro y hy;exact (restriction_eval sub y hy u).trans (h y hy)
  have sz:variableAt X i∈P:=(ker _).mpr (fun y hy=>(atPoint_var ..).trans (zero y hy))
  refine ⟨⟨RingHom.ker_isPrime _,Ideal.span_le.mpr (Set.singleton_subset_iff.mpr sz)⟩,?_⟩
  intro Q hQ qp
  letI:Q.IsPrime:=hQ.1
  let Z:=spatial Q
  have yr:Y⊆Z:=by
    intro y hy;exact ⟨atPoint X y (sub hy),fun u hu=>(ker u).mp (qp hu) y hy,funext (fun j=>atPoint_var _ _ _ j)⟩
  have base:Z⊆{z∈X|z i=0}:=by
    rintro _ ⟨τ,hτ,rfl⟩;exact ⟨coord_place_actual X px τ,hτ _ (hQ.2 (Ideal.mem_span_singleton_self _))⟩
  have prime:ClosedPrime (hull Z):=by
    apply hull_prime (py.1.mono yr)
    intro f g pf pg van
    obtain ⟨F,ef⟩:=as_polynomial pf;obtain ⟨G,eg⟩:=as_polynomial pg
    let mk:=Ideal.Quotient.mk (coordIdeal X)
    have fg:mk F*mk G∈placeIdeal (placeVariety Q):=by
      intro τ h;rw [map_mul,coord_ev,coord_ev,←ef,←eg]
      exact van _ ⟨τ,h,rfl⟩
    rw [placeIdeal_primeVariety] at fg
    exact (hQ.1.mem_or_mem fg).imp
      (fun z _ ⟨τ,h,e⟩=>e ▸ ((ef _).trans ((coord_ev ..).symm.trans (h _ z))))
      (fun z _ ⟨τ,h,e⟩=>e ▸ ((eg _).trans ((coord_ev ..).symm.trans (h _ z))))
  have hZ:hull Z=Y:=maxim _ (yr.trans (subset_hull _)) (fun x hx=>
    ⟨px.2.1 _ (fun f p h=>hx f p (fun z hz=>h z (base hz).1)),hx _ (Poly.x i) (fun z hz=>(base hz).2)⟩) prime
  intro u hu;rw [←placeIdeal_primeVariety Q];intro τ hτ
  let z:=fun j=>τ (variableAt X j)
  have zY:z∈Y:=hZ ▸ subset_hull Z ⟨τ,hτ,rfl⟩
  obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective u
  rw [coord_ev];change atPoint X z (sub zY) (Ideal.Quotient.mk _ p)=0
  exact (ker _).mp hu z zY
end EAC.ResultI.Pivot15
end
