module
public import StrictReciprocalWalls16
public import OrdinaryFlatCoverage16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d}
def jet (j:↥L.jets):WeightCone d→L[ℝ]WeightCone n:=j.val.toContinuousLinearMap
def Catalogue.occ (C:Catalogue L)(i:Chamber C.walls)(j:↥L.jets):ℕ:=C.mass i.val j.val
def baseCell {H:Finset (Cut d)}(i:Chamber H):Cell (WeightCone d):=(chamberRep i).C
theorem flux_convert (c:Branch d n→ℕ)(o u:WeightCone d)(z:WeightCone n):
    chamberFlux (jet (L:=L)) (fun j=>c j.val) o u z=vectorFlux L.jets c o u z:=by
  classical
  unfold chamberFlux vectorFlux
  rw [←Finset.sum_coe_sort L.jets (fun j:Branch d n=>if j o=z then (c j:ℝ)•j u else (0:WeightCone n))]
  apply Finset.sum_congr rfl;intro j _
  by_cases eq:j.val o=z
  · have eq':jet j o=z:=eq;rw [if_pos eq',if_pos eq];rfl
  have eq':jet j o≠z:=eq;rw [if_neg eq',if_neg eq]
theorem vectorFlux_neg (J:Finset (Branch d n)) (c:Branch d n→ℕ)(o u:WeightCone d)(z:WeightCone n):
    vectorFlux J c o (-u) z= - vectorFlux J c o u z:=by
  unfold vectorFlux;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro j _
  by_cases p:j o=z <;> simp [p]

/-- Pointwise wall conservation of the *same* physical masses that describe
the generic fibres, with representatives and both adjacent codes identified. -/
theorem Catalogue.wall_flux (C:Catalogue L)(M:Model W e)(ih:Fin d):
    WallFlux baseCell (jet (L:=L)) C.occ:=by
  intro i x k wall
  let B:=chamberRep i
  change Fin B.C.m at k
  change B.C.Wall x k at wall
  let f:Cut d:=(B.C.a k).toLinearMap
  have fn:f≠0:=fun eq=>B.C.nz_facet k (ContinuousLinearMap.ext fun v=>LinearMap.congr_fun eq v)
  obtain ⟨r,tr⟩:=positive_transverse fn
  have xk:x∈f.ker:=(B.active_iff x k).mp wall.2.1
  have nb:∀ᶠo in 𝓝 (⟨x,xk⟩:f.ker),SameSigns C.walls o.val x:=B.signs_near wall C.reduced
  obtain ⟨G,Gsub,Gop,xG⟩:=mem_nhds_iff.mp nb
  obtain ⟨o,go,mob,sep⟩:=wall_separating_sample L.jets f (direction r) tr Gop ⟨_,xG⟩
  have sg:SameSigns C.walls o.val x:=Gsub go
  have simple:SimpleAlong C.walls o.val (direction r):=fun a ha ho=>B.simple_trans wall C.reduced tr a ha ((sg ⟨a,ha⟩).1.mp ho)
  let u:=if f (direction r)<0 then direction r else -(direction r)
  have neg:B.C.a k u<0:=by
    change f u<0;rcases lt_or_gt_of_ne tr with lt|gt
    · simpa [u,lt] using lt
    simpa [u,gt.not_gt] using gt
  obtain ⟨i',hc,l,wall',tan,neg'⟩:=B.across wall C.reduced neg
  have ci:side C.walls o.val u=i.val:=(sg.sides u).trans (B.inward_code wall C.reduced neg)
  have ci':side C.walls o.val (-u)=i'.val:=(sg.sides (-u)).trans hc.symm
  refine ⟨i',l,o.val,u,wall',tan,neg,neg',?_,?_⟩
  · intro j j' eq
    have same:∀z∈f.ker,j.val z=j'.val z:=(sep _ j.property _ j'.property).mp eq
    exact ⟨same x xk,fun v hv=>same v hv.2⟩
  intro z;change chamberFlux (jet (L:=L)) (fun j:↥L.jets=>C.mass i.val j.val) _ _ _=chamberFlux (jet (L:=L)) (fun j:↥L.jets=>C.mass i'.val j.val) _ _ _
  rw [flux_convert,flux_convert,←ci,←ci']
  have eq:=C.balance M ih o.val r mob simple z
  by_cases step:f (direction r)<0
  · simpa [u,step] using eq
  simpa only [u,if_neg step,neg_neg,vectorFlux_neg,neg_inj] using eq.symm

def Catalogue.bank (C:Catalogue L):Occupied C.occ→Cell (WeightCone n):=
  graphBank baseCell (realRows L.frame).toContinuousLinearMap jet (fun j=>L.onto _ j.property) C.occ
theorem Catalogue.balanced_bank (C:Catalogue L)(M:Model W e)(ih:Fin d):Balanced C.bank:=
  balanced_graph_bank _ _ _ _ _ (fun i=>(chamberRep i).full) (C.wall_flux M ih)
theorem Catalogue.pure_bank (C:Catalogue L):PureDim C.bank (F:=WeightCone d):=
  fun i=>Cell.graph_pure _ _ _ (L.onto _ i.val.2.property) (chamberRep i.val.1).full
theorem Catalogue.bank_carrier (C:Catalogue L)(s:Occupied C.occ):
    (C.bank s).carrier=s.val.2.val '' closure (patch C.walls s.val.1.val):=by
  rw [←(chamberRep s.val.1).shape];exact Cell.graph_carrier _ _ _ (L.onto _ s.val.2.property)
end EAC.ResultI.StrictCone.Newton16
end
