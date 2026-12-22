module
public import ECCountCharacterGrid16
public import StrictUnitPhase16
public import StrictTupleGeometry14
public import StrictDenseConstructible14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
theorem torus_norm_points (r:Space d)(D:BP d)(nz:D≠0):
    ∃u:Vec d,Torus u ∧logvec u=r ∧eval u D≠0:=by
  classical
  have pn:(∏i:Fin d,(X i:BP d))≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>X_ne_zero i
  obtain ⟨u,un,ls⟩:=phase_norm_points r _ (mul_ne_zero nz pn)
  rw [map_mul,map_prod] at un
  obtain ⟨a,b⟩:=mul_ne_zero_iff.mp un
  exact ⟨u,fun i=>by simpa using Finset.prod_ne_zero_iff.mp b i (Finset.mem_univ _),funext ls,a⟩

theorem modulus_transport (P:Vec d→Prop)
    (hc:PlaceConstructible (BP d) (fun φ=>P (slot φ)))
    (r₀:Space d)(all:∀v:Vec d,Torus v→logvec v=r₀→P v):
    ∃D:BP d,D≠0 ∧(∀v:Vec d,eval v D≠0→P v) ∧
        ∀r:Space d,∃u:Vec d,Torus u ∧logvec u=r ∧P u:=by
  obtain ⟨Z,zc,valid⟩:=hc
  have at_point (v:Vec d):slot (aeval v : BP d→ₐ[ℂ]ℂ)=v:=by funext i;simp [slot]
  have dense:∀a:BP d,a≠0→∃φ:BP d→ₐ[ℂ]ℂ,φ a≠0 ∧placePoint φ∈Z:=by
    intro a an
    obtain ⟨v,vt,vr,va⟩:=torus_norm_points r₀ a an
    refine ⟨aeval v,by simpa using va,(valid _).mp ?_⟩
    change P (slot (aeval v));rw [at_point];exact all v vt vr
  obtain ⟨D,dn,openZ⟩:=principal_of_generic zc (generic_of_dense zc dense)
  have grab (v:Vec d)(vn:eval v D≠0):P v:=by
    rw [←at_point v];apply (valid _).mpr;apply openZ;simpa using vn
  exact ⟨D,dn,grab,fun r=>by obtain ⟨v,vt,vr,vn⟩:=torus_norm_points r D dn;exact ⟨v,vt,vr,grab v vn⟩⟩
end EAC.ResultI.Phase15
end

