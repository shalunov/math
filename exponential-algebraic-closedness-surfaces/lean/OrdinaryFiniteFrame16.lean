module
public import OrdinaryFinitePlaces16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Return14
variable {n d:ℕ} {W S:Set (Point n)}
def fibre (W:Set (Point n)) (B:Rows d n) (u:Vec d):Set (Point n):={p∈W|monMap B p.2=u}
theorem fibre_closed (hc:ClosedG W) (B:Rows d n) (u:Vec d):ClosedG (fibre W B u):=by
  refine ⟨fun p h=>hc.1 p h.1,fun p ht all=>⟨hc.2 p ht (fun f pf h=>all f pf (fun y hy=>h y hy.1)),?_⟩⟩
  funext i
  obtain ⟨g,b,pg,pb,rat⟩:=signal_regular (character (B i))
  let F:=fun z=>g z-u i*b z
  have van(q)(h:q∈fibre W B u):F (coords q)=0:=by
    have eq:chi (B i) q.2=u i:=congrFun h.2 i
    have rr:= (rat q (hc.1 q h.1)).2
    change chi (B i) q.2 * b (coords q)=g (coords q) at rr
    rw [eq] at rr;exact sub_eq_zero.mpr rr.symm
  have h:=all F (pg.sub ((Poly.c _).mul pb)) van
  have rr:chi (B i) p.2*b (coords p)=g (coords p):=(rat p ht).2
  exact mul_right_cancel₀ (rat p ht).1 (rr.trans (sub_eq_zero.mp h))

theorem bounded_toric_points (hc:ClosedG S) (M:ℝ) (bd:∀p∈S,‖logvec p.2‖≤M):
    (Prod.snd '' S).Finite:=by
  classical
  let A:=Normal14.RegularRing S
  let tor:=fun τ:A→ₐ[ℂ]ℂ=>Torus (Normal14.placePoint τ).2
  have test:PlaceConstructible A tor:=all_test _ (fun i=>neq_zero_test (Normal14.var S (.inr i)))
  let pcs:=fun i:Fin n=>{z:ℂ|∃τ:A→ₐ[ℂ]ℂ,tor τ ∧ τ (Normal14.var S (.inr i))=z}
  have each (i:Fin n):(pcs i).Finite:=by
    apply scalar_bounded test _ (Real.exp M)
    intro τ h
    let p:=Normal14.placePoint τ
    have mem:p∈S:=Normal14.place_actual hc τ h
    have ln:Real.log ‖p.2 i‖≤M:=(le_abs_self _).trans ((norm_le_pi_norm (logvec p.2) i).trans (bd p mem))
    change ‖p.2 i‖≤Real.exp M
    nth_rw 1 [←Real.exp_log (norm_pos_iff.mpr (h i))]
    exact Real.exp_le_exp.mpr ln
  letI (i:Fin n):Fintype ↥(pcs i):=(each i).fintype
  let mk:((i:Fin n)→↥(pcs i))→Vec n:=fun f i=>(f i).val
  apply (finite_range mk).subset
  rintro z ⟨p,hp,rfl⟩
  let τ:=Normal14.residueEval p hp
  have val(i:Coord n):τ (Normal14.var S i)=coords p i:=MvPolynomial.eval_X i
  have eq:Normal14.placePoint τ=p:=Prod.ext (funext fun i=>val (.inl i)) (funext fun i=>val (.inr i))
  exact ⟨fun i=>⟨p.2 i,τ,(show tor τ by change Torus (Normal14.placePoint τ).2;rw [eq];exact hc.1 p hp),val (.inr i)⟩,rfl⟩

/-- A single actual monomial map of the target dimension has finite
fibres everywhere on the torus projection, not merely on its generic
étale open. Uniform logarithmic properness also holds over moving fibres. -/
theorem finite_character_frame {W:Set (Point (d+2))} (hc:ClosedG W) (hd:¬AtLeast W Prod.snd (d+1)):
    ∃B:Rows d (d+2),∃C:ℝ,0<C ∧ (∀p∈W,‖logvec p.2‖≤C*(1+‖logvec (monMap B p.2)‖)) ∧
    ∀u, (Prod.snd '' fibre W B u).Finite:=by
  obtain ⟨B,C,pos,bd⟩:=proper_character_frame hc hd
  exact ⟨B,C,pos,bd,fun u=>bounded_toric_points (fibre_closed hc B u) _ (fun p hp=>(hp.2 ▸ bd p hp.1 : ‖logvec p.2‖≤C*(1+‖logvec u‖)))⟩
end EAC.ResultI.StrictCone.Ordinary16
end
