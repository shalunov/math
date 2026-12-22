module
public import ProjectiveEndsPrimitive16
public import StrictNormalizedCharts15
@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open Normal14 StrictCone
variable {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra (BP 2) S]
  [IsScalarTower ℂ (BP 2) S] [FaithfulSMul (BP 2) S] [Algebra.IsIntegral (BP 2) S]
  [Module.Finite (BP 2) S] [Algebra.FiniteType ℂ S] {n:ℕ}

theorem generic_place_end (s:Fin n→S) (A B:Set (Vec n)) (oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(r:ℝ)
    (cover:∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→τ∘s∈A∪B):
    ∃D:BasePoly,D≠0 ∧ ((∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→MvPolynomial.eval (baseValue (d:=2) τ) D≠0→τ∘s∈A) ∨
      (∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→MvPolynomial.eval (baseValue (d:=2) τ) D≠0→τ∘s∈B)):=by
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=BP 2) (S:=S)
  choose c cn N rel using fun i=>coord (s i)
  let P:=minpoly (BP 2) w
  have iw:=Algebra.IsIntegral.isIntegral (R:=BP 2) w
  let G:BP 2:=∏i,c i
  have gn:G≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>cn i)
  let domainZ:Set (Vec 2 × ℂ):={v|MvPolynomial.eval v.1 G≠0}
  have domO:IsOpen domainZ:=isOpen_iff_mem_nhds.mpr (fun v good=>((polynomial_analytic G _).continuousAt.comp continuousAt_fst).eventually_ne good)
  let Y:=fun t:Vec 2 × ℂ=>fun i=>height (N i) t/MvPolynomial.eval t.1 (c i)
  have nc {u:Vec 2} (good:MvPolynomial.eval u G≠0) (i):MvPolynomial.eval u (c i)≠0:=
    Finset.prod_ne_zero_iff.mp (show ∏j,MvPolynomial.eval u (c j)≠0 by simpa only [G,map_prod] using good) i (Finset.mem_univ _)
  have cont (v) (mem:v∈domainZ):ContinuousAt Y v:=continuousAt_pi.mpr fun i=>(analytic_height (N i) v).continuousAt.div
    ((polynomial_analytic (c i) _).continuousAt.comp continuousAt_fst) (nc mem i)
  let labels:=fun (T:Set (Vec n))=>domainZ∩Y ⁻¹' T
  have op {T:Set (Vec n)}(h:IsOpen T):IsOpen (labels T):=isOpen_iff_mem_nhds.mpr fun v mem=>
    inter_mem (domO.mem_nhds mem.1) ((cont _ mem.1).eventually (h.mem_nhds mem.2))
  have dj:Disjoint (labels A) (labels B):=Set.disjoint_left.mpr fun _ x y=>Set.disjoint_left.mp dis x.2 y.2
  have formula {u:Vec 2}(τ:S→ₐ[ℂ]ℂ)(over:overPlace (MvPolynomial.aeval u) τ)(good:MvPolynomial.eval u G≠0):
      τ∘s=Y (u,τ w):=by
    funext i;apply (eq_div_iff (nc good i)).mpr
    have v:=congrArg τ (rel i)
    rw [map_mul,over,height_place over] at v;exact (mul_comm ..).trans v
  have sheets:∀u,exterior r u→MvPolynomial.eval u G≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈labels A∪labels B:=by
    intro u far good t root
    obtain ⟨τ,over,id⟩:=lift_minroot w (MvPolynomial.aeval u) t ((Polynomial.eval₂_eq_eval_map _).trans root)
    have eq:baseValue (d:=2) τ=u:=funext (fun i=>(over (MvPolynomial.X i)).trans (MvPolynomial.aeval_X u i))
    have hit:=cover τ (eq ▸ far)
    rw [formula τ over good,id] at hit
    exact hit.elim (fun h=>Or.inl ⟨good,h⟩) (fun h=>Or.inr ⟨good,h⟩)
  obtain ⟨D,dn,choice⟩:=primitive_surface_end P (minpoly.monic iw) (minpoly.irreducible iw) (minpoly.natDegree_pos iw).ne' _ _ (op oa) (op ob) dj r G gn sheets
  have back (T:Set (Vec n))(all:∀u,exterior r u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈labels T):
      ∀τ:S→ₐ[ℂ]ℂ,exterior r (baseValue (d:=2) τ)→MvPolynomial.eval (baseValue (d:=2) τ) D≠0→τ∘s∈T:=by
    intro τ far good
    let u:=baseValue (d:=2) τ
    have over:=over_baseValue (d:=2) τ
    have root:(specializeAt P u).eval (τ w)=0:=(height_place over P w).symm.trans ((congrArg τ (minpoly.aeval _ _)).trans (map_zero _))
    have hit:=all u far good (τ w) root
    rw [formula τ over hit.1];exact hit.2
  exact ⟨D,dn,choice.imp (back A) (back B)⟩
end EAC.ResultI.Pivot15.Ends
end
