module
public import ECCountLaurentUnits16
@[expose] public section
noncomputable section
open Polynomial Set AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative.Slab Leaf16.Clock
variable {K:Type}[Field K]{m:ℕ}
def clockMap:LaurentRing K m→+*LaurentRing (T K) m:=
  mapRingHom _ ((algebraMap K[X] (T K)).comp Polynomial.C)
theorem clock_support (f:LaurentRing K m):(clockMap f).coeff.support=f.coeff.support:=by
  ext i;simp only [Finsupp.mem_support_iff,clockMap,coeff_mapRingHom,RingHom.comp_apply]
  apply not_congr
  rw [map_eq_zero_iff _ (IsFractionRing.injective K[X] (T K)),Polynomial.C_eq_zero]
theorem clock_factors [Infinite K](g:LaurentRing K m)(a b:LaurentRing (T K) m)(e:clockMap g=a*b):
    ∃A B:LaurentRing K m,g=A*B ∧ A.coeff.support=a.coeff.support ∧ B.coeff.support=b.coeff.support ∧
      (∀q:LaurentRing K m,a=clockMap q→A=q):=by
  let F:Bool→LaurentRing (T K) m:=fun i=>if i then b else a
  obtain ⟨d,nd,φ,inj,comm,P,p,supp⟩:=spread_laurent_family (R:=K[X]) F
  have ex:∃z:K,d.eval z≠0:=by
    by_contra! h
    exact nd (Polynomial.funext (by simpa using h))
  obtain ⟨z,nz⟩:=ex
  obtain ⟨η,hη⟩:=specialize_on_open d (Polynomial.evalRingHom z) nz
  let j:K→+*Localization.Away d:=(algebraMap K[X] _).comp Polynomial.C
  let up:=mapRingHom (Fin m→ℤ) j
  let E:=mapRingHom (Fin m→ℤ) η
  have base(q:LaurentRing K m):mapRingHom _ φ (up q)=clockMap q:=by
    ext v; simp only [up,coeff_mapRingHom,clockMap,j,RingHom.comp_apply];apply comm
  have down(q:LaurentRing K m):E (up q)=q:=by
    ext v; simp only [E,up,coeff_mapRingHom,j,RingHom.comp_apply,hη];simp
  have reflect:Function.Injective (mapRingHom (Fin m→ℤ) φ):=AddMonoidAlgebra.map_injective φ.toAddMonoidHom inj
  have pa:mapRingHom _ φ (P false)=a:=p false
  have pb:mapRingHom _ φ (P true)=b:=p true
  have eq:up g=P false*P true:=reflect (by rw [map_mul,base,pa,pb,e])
  refine ⟨E (P false),E (P true),?_,supp K η false,supp K η true,?_⟩
  · rw [←map_mul,←eq,down]
  · intro q h
    rw [reflect (pa.trans (h.trans (base q).symm)),down]
theorem clock_irreducible [Infinite K] {G:LaurentRing K m}(irr:Irreducible G):Irreducible (clockMap G):=by
  refine ⟨fun hu=>irr.not_isUnit ((unit_of_matching_support (clock_support G)).mp hu),?_⟩
  intro a b e
  obtain ⟨A,B,eq,sa,sb,_⟩:=clock_factors G a b e
  exact (irr.isUnit_or_isUnit eq).imp (unit_of_matching_support sa).mp (unit_of_matching_support sb).mp
theorem clock_dvd [Infinite K] (G R:LaurentRing K m):clockMap G ∣ clockMap R ↔ G∣R:=by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨A,B,eq,_,_,h⟩:=clock_factors R _ b e
    exact ⟨B,(h _ rfl) ▸ eq⟩
  · exact map_dvd clockMap
end EAC.ResultI.Weighted15.Block16
end
