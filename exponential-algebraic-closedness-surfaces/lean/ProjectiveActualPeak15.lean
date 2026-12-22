module
public import ProjectivePeakDomain15
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 StrictInitial
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
def insert0 (z:Vec n):Vec (n+1):=Fin.cons 0 z
theorem insert0_tail (x:Vec (n+1)) (h:x 0=0):insert0 (Fin.tail x)=x:=by
  funext j;cases j using Fin.cases with | zero=>exact h.symm | succ j=>rfl
theorem insert0_poly (j:Fin (n+1)):Poly (fun z:Vec n=>insert0 z j):=by
  cases j using Fin.cases with | zero=>exact Poly.c 0 | succ j=>exact Poly.x j
def peakPiece (a:Fin n) (D:Set (Vec n)):Set (Vec (n+1)):=insert0 '' StrictInitial.chart D a
theorem prime_image_hull {N:ℕ} {X:Set (Vec n)} (px:ClosedPrime X) (f:Vec n→Vec N)
    (hf:∀j,Poly (fun x=>f x j)):ClosedPrime (hull (f '' X)):=by
  apply hull_prime (px.1.image f)
  intro g h pg ph van
  exact (px.2.2 (g∘f) (h∘f) (pg.comp f hf) (ph.comp f hf)
    (fun x hx=>van _ ⟨x,hx,rfl⟩)).imp (fun q _ ⟨x,hx,e⟩=>e ▸ q x hx) (fun q _ ⟨x,hx,e⟩=>e ▸ q x hx)
theorem peak_geometry (H:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    let X:Set (Vec (n+1)):=totalChart V a
    let Y:=peakPiece a D
    Y⊆X ∧ ClosedPrime Y ∧ (∀y∈Y,y 0=0) ∧
    ∀Z,Y⊆Z→Z⊆{z∈X|z 0=0}→ClosedPrime Z→Z=Y:=by
  obtain ⟨sub,pr,mx,_⟩:=component H a some
  let Y:=peakPiece a D
  have ys:Y⊆totalChart V a:=by
    rintro _ ⟨y,hy,rfl⟩;exact (originSection V a ⟨y,sub hy⟩).prop
  have y0:∀y∈Y,y 0=0:=by rintro _ ⟨y,hy,rfl⟩;rfl
  have cl:hull Y=Y:=by
    apply le_antisymm _ (subset_hull _);intro x hx
    have h0:x 0=0:=hx _ (Poly.x 0) y0
    have ht:Fin.tail x∈StrictInitial.chart D a:=by
      apply pr.2.1;intro f pf van
      exact hx (f∘Fin.tail) (pf.comp _ (fun j=>Poly.x j.succ)) (by rintro _ ⟨y,hy,rfl⟩;exact van y hy)
    exact ⟨_,ht,insert0_tail x h0⟩
  have yp:ClosedPrime (hull Y):=prime_image_hull pr insert0 insert0_poly
  rw [cl] at yp
  refine ⟨ys,yp,y0,?_⟩
  intro Z yZ zS zp
  let W:=hull (Fin.tail '' Z)
  have wp:ClosedPrime W:=prime_image_hull zp Fin.tail (fun j=>Poly.x j.succ)
  have inc:StrictInitial.chart D a⊆W:=by
    intro y hy;exact subset_hull _ ⟨insert0 y,yZ ⟨y,hy,rfl⟩,rfl⟩
  have wb:W⊆boundaryChart V a:=by
    apply Set.Subset.trans _ ((closed_iff _).mp (boundary_closed V a))
    intro z hz f pf van;apply hz f pf;rintro _ ⟨x,hx,rfl⟩
    have m:=zS hx
    have b:Fin.tail x∈boundaryChart V a:=by
      change deform 0 (Fin.tail x)∈zHull _;rw [←m.2];exact m.1
    exact van _ b
  have eq:=mx W inc wb wp
  apply Set.Subset.antisymm _ yZ;intro x hx
  exact ⟨Fin.tail x,eq ▸ subset_hull (Fin.tail '' Z) ⟨x,hx,rfl⟩,insert0_tail x (zS hx).2⟩

/-- For the actual additive projective chart and the actual chosen moving
boundary component, its finite normalization has a height-one divisor
dominating it. The local ring is a genuine DVR, not an input. -/
theorem actual_peak (hv:Irred V) (H:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0) :
    let X:Set (Vec (n+1)):=totalChart V a
    let A:=CoordRing X
    letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv H a some).1
    let Y:=peakPiece a D
    let inc:Y⊆X:=(peak_geometry H a some).1
    let P:=RingHom.ker (restrictCoord inc).toRingHom
    let N:=integralClosure A (FractionRing A)
    P∈(Ideal.span {variableAt X 0}).minimalPrimes ∧
    ∃Q:Ideal N,∃pr:Q.IsPrime,Q.comap (algebraMap A N)=P ∧
      Q∈(Ideal.span {algebraMap A N (variableAt X 0)}).minimalPrimes ∧ Q.height=1 ∧
      IsDiscreteValuationRing (Localization.AtPrime Q) :=by
  let X:Set (Vec (n+1)):=totalChart V a
  let A:=CoordRing X
  obtain ⟨px,ns⟩:=physical_prime hv H a some
  letI:(coordIdeal X).IsPrime:=coordPrime X px
  letI:Algebra.FiniteType ℂ (CoordRing X):=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal X)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  obtain ⟨iY,py,van,mx⟩:=peak_geometry H a some
  have pm:=section_minimal px py iY 0 van mx
  exact ⟨pm,normalized_peak (variableAt X 0) ns _ pm⟩
end EAC.ResultI.Pivot15
end
