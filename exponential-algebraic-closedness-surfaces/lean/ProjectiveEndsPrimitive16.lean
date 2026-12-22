module
public import ProjectiveEndsPartition16
@[expose] public section
noncomputable section
open Polynomial Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Pivot15.Ends
open StrictCone

theorem root_in_factor {P:Polynomial BasePoly} (A:Set (Vec 2 × ℂ)) (u:Vec 2) (t:ℂ)
    (z:(fibreFactor P A u).eval t=0):(u,t)∈A:=by
  rw [fibreFactor_eval,factorVal,Finset.prod_eq_zero_iff] at z
  obtain ⟨x,mem,h⟩:=z
  exact (sub_eq_zero.mp h).symm ▸ (Finset.mem_filter.mp mem).2
/-- One end for a finite irreducible primitive surface over the bidimensional
base. A disjoint ambient open labelling of *all* exterior roots cannot have
both labels on its simple fibres. -/
theorem exterior_single_label (P:Polynomial BasePoly)(mon:P.Monic)(irr:Irreducible P)(pd:P.natDegree≠0)
    (A B:Set (Vec 2 × ℂ))(oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(R:ℝ)(D:BasePoly)(dn:D≠0)
    (cover:∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈A∪B)
    (reg:∀u,MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(specializeAt P u).derivative.eval t≠0):
    (∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈A) ∨
    (∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈B):=by
  obtain ⟨F,hF⟩:=factor_continuation P mon pd A B oa ob dis R D cover reg
  obtain ⟨G,hG⟩:=factor_continuation P mon pd B A ob oa dis.symm R D (by simpa only [union_comm] using cover) reg
  have identity:F*G=C (D^4)*P:=by
    apply exterior_eq R D dn;intro u hu nz
    change (F*G).map _=(C _*P).map _
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,map_pow]
    change specializeAt F u*specializeAt G u=C ((MvPolynomial.eval u D)^4)*specializeAt P u
    rw [hF u hu,hG u hu,←fibre_partition P mon A B dis u (cover u hu nz) (reg u nz), map_pow,map_pow]
    ring
  have hit:P∣F*G:=identity ▸ dvd_mul_left _ _
  have all (S:Set (Vec 2 × ℂ))(H:Polynomial BasePoly)(div:P∣H)
      (eq:∀u,exterior R u→specializeAt H u=C ((MvPolynomial.eval u D)^2)*fibreFactor P S u):
      ∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈S:=by
    intro u hu nz t root;apply root_in_factor
    have ed:specializeAt P u∣specializeAt H u:=by obtain ⟨J,rfl⟩:=div;exact ⟨specializeAt J u,Polynomial.map_mul ..⟩
    have z:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero ed root
    rw [eq u hu,eval_mul,eval_C] at z
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ nz)
  exact (irr.prime.dvd_or_dvd hit).imp (fun d=>all A F d hF) (fun d=>all B G d hG)

theorem primitive_surface_end (P:Polynomial BasePoly)(mon:P.Monic)(irr:Irreducible P)(pd:P.natDegree≠0)
    (A B:Set (Vec 2 × ℂ))(oa:IsOpen A)(ob:IsOpen B)(dis:Disjoint A B)(R:ℝ)(G:BasePoly)(gn:G≠0)
    (cover:∀u,exterior R u→MvPolynomial.eval u G≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈A∪B):
    ∃D:BasePoly,D≠0 ∧ ((∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈A) ∨
    (∀u,exterior R u→MvPolynomial.eval u D≠0→∀t,(specializeAt P u).eval t=0→(u,t)∈B)):=by
  obtain ⟨D,ne,a,b,h⟩:=discriminant_denominator P irr pd
  refine ⟨D*G,mul_ne_zero ne gn,exterior_single_label P mon irr pd A B oa ob dis R (D*G) (mul_ne_zero ne gn) (fun u hu nz=>cover u hu (right_ne_zero_of_mul (by simpa only [map_mul] using nz))) ?_⟩
  intro u nz' t root der
  have nz:MvPolynomial.eval u D≠0:=left_ne_zero_of_mul (by simpa only [map_mul] using nz')
  have e:=congrArg (fun q:Polynomial BasePoly=>(specializeAt q u).eval t) h
  simpa only [specializeAt,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,
    eval_mul,eval_C,←derivative_map] using
    (show False from by
      change ((a*P+b*P.derivative).map _).eval t=(C D|>.map _).eval t at e
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C,←derivative_map] at e
      exact nz (by simpa only [show (P.map (MvPolynomial.eval u)).eval t=0 from root,show ((P.map (MvPolynomial.eval u)).derivative).eval t=0 from der,mul_zero,add_zero] using e.symm))
end EAC.ResultI.Pivot15.Ends
end
