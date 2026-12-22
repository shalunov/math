module
public import WeightedSpatialFrame16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Algebra Cardinal KaehlerDifferential
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path Count.HP.Path.Forms StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{k:ℕ}
def rowForm (x y:R):Ω[R⁄ℂ]:=KaehlerDifferential.D ℂ R y-y • KaehlerDifferential.D ℂ R x
def frame (x y:Fin k→R)(u:R):Fin (k+1)→Ω[R⁄ℂ]:=Fin.cons (KaehlerDifferential.D ℂ R u) (fun i=>rowForm (x i) (y i))
def incR : R→+*Kf R:=algebraMap R _
theorem map_frame (x y:Fin k→R)(u:R):km∘frame x y u=Fin.cons (KaehlerDifferential.D ℂ (Kf R) (incR u)) (fun i=>regularForm (incR (x i)) (incR (y i))):=by
  funext i;refine Fin.cases (by exact map_D ℂ ℂ R (Kf R) u) (fun j=>?_) i
  simp only [Function.comp_apply,frame,Fin.cons_succ,rowForm,regularForm,map_sub,map_smul,map_D]
  unfold incR;rw [IsScalarTower.algebraMap_smul]

def IsFull (x y:Fin k→R)(u:R):Prop:=Submodule.span (Kf R) (range (km∘frame x y u))=⊤

/-- On one explicit principal open, every analytic logarithmic tangent is the same
rational velocity times the free-coordinate derivative; no generic point or faithful
specialization assumed on any real slice. -/
theorem physical_velocity (x y:Fin k→R)(u:R)(full:IsFull x y u)(z:R):
    ∃d:R,d≠0 ∧ ∃h:R,∀(E:Type)[Field E][Algebra ℂ E][Algebra R E][IsScalarTower ℂ R E],
      ∀D:Derivation ℂ R E,algebraMap R E d≠0→
      (∀i,D (y i)=algebraMap R E (y i)*D (x i))→
      D z=(algebraMap R E h/algebraMap R E d)*D u:=by
  let v:=frame x y u
  have mem:km (KaehlerDifferential.D ℂ R z)∈Submodule.span (Kf R) (range (km∘v)):=by rw [show Submodule.span (Kf R) (range (km∘v))=⊤ from full];trivial
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun (Kf R)).mp mem
  obtain ⟨d,dn,N,_,eq⟩:=spread_form _ v c hc.symm
  refine ⟨d,dn,N 0,?_⟩;intro E ef ca ra tower D nz log
  have e:=specialized_form D _ v d N eq nz
  have null(i:Fin k):D.liftKaehlerDifferential (v i.succ)=0:=by
    change D.liftKaehlerDifferential (rowForm (x i) (y i))=0
    rw [rowForm,map_sub,map_smul,Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D,Algebra.smul_def,log,sub_self]
  rw [Fin.sum_univ_succ] at e
  have e0:D.liftKaehlerDifferential (v 0)=D u:=Derivation.liftKaehlerDifferential_comp_D _ _
  simpa only [e0,null,mul_zero,Finset.sum_const_zero,add_zero,Derivation.liftKaehlerDifferential_comp_D] using e

end EAC.ResultI.Weighted15.Leaf16.Spread
end
