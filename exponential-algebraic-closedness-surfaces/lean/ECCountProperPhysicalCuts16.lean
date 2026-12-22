module
public import ECCountOriginalCoordinates16
public import StrictFiniteComponents16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows StrictInitial Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
/-- Decompose the original principal exceptional set and show that the TRUE
residual images of its components remain proper in the full coordinate
image. Projection cannot lose badness because the two integral row blocks
recover the original point. -/
theorem original_exceptions (F:ResidualFrame L B)(cv:ClosedG V){f:(Coord n→ℂ)→ℂ}(pf:Poly f)(live:∃p∈V,f (coords p)≠0):
    ∃J:ℕ,∃Z:Fin J→Set (Vec ((n+B.h)+(n-B.h))),
      (∀i,ClosedPrime (Z i) ∧Z i⊂residualTotal V B.L F.S) ∧
      ∀p∈V,f (coords p)=0→∃i,residualSlot B.L F.S p∈Z i:=by
  classical
  obtain ⟨A,hA,uni⟩:=finite_closed_components _ (equation_closed cv pf)
  let e:=A.equivFin.symm
  let Z (i:Fin A.card):=residualTotal (e i).val B.L F.S
  refine ⟨_,Z,fun i=>?_,?_⟩
  · obtain ⟨ca,ia⟩:=hA _ (e i).property
    have sub:(e i).val⊆equationCut V f:=by intro p hp;rw [uni];exact mem_iUnion₂.mpr ⟨_,(e i).property,hp⟩
    have inn:Z i⊆residualTotal V B.L F.S:=fun _ hx g pg vanish=>hx g pg (fun _ ⟨p,pa,e⟩=>vanish _ ⟨p,(sub pa).1,e⟩)
    obtain ⟨p,pv,nz⟩:=live
    have ht:=cv.1 _ pv
    let u:=residualSlot B.L F.S p
    have torH:Torus (resH (n:=n) (h:=B.h) (k:=n-B.h) u):=(res_read _ _ p).2.1 ▸ mon_torus _ ht
    have torS:Torus (resS (n:=n) (h:=B.h) (k:=n-B.h) u):=(res_read _ _ p).2.2 ▸ mon_torus _ ht
    refine ⟨residual_prime ca ia _ _,ssubset_of_subset_of_ne inn ?_⟩
    intro same
    have um:u∈Z i:=same ▸ (show u∈residualTotal V B.L F.S from fun g pg van=>van _ ⟨p,pv,rfl⟩)
    have pa:=closed_residual_lift _ ca B.L F.S B.baseLift F.R F.blocks.2.1 um torH torS
    have eq:resBack B.baseLift F.R u=p:=by
      have r:=res_read B.L F.S p
      refine Prod.ext r.1 ?_
      change monMap B.baseLift (resH u)*monMap F.R (resS u)=_
      rw [r.2.1,r.2.2,←mon_comp _ _ ht,←mon_comp _ _ ht,←mon_plus _ _ ht,F.blocks.2.1,mon_one]
    exact nz (sub (eq ▸ pa)).2
  · intro p pv bad
    obtain ⟨a,ha,ap⟩:=mem_iUnion₂.mp (uni ▸ (show p∈equationCut V f from ⟨pv,bad⟩))
    let i:=e.symm ⟨a,ha⟩
    have pa:p∈(e i).val:=by simpa [i] using ap
    exact ⟨i,fun g pg van=>van _ ⟨p,pa,rfl⟩⟩
end EAC.ResultI.Phase15
end

