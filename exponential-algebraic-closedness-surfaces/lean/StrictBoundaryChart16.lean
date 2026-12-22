module
public import StrictProperTorus16
public import StrictCornerResidue15
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Toric16
open StrictCone
variable {n d:ℕ} {W V:Set (Point n)} {R:Point n→Prop}

def signedRow (e:Bool) (i:Option (Fin d)) : Row d :=
  i.elim 0 (fun j=>Pi.single j (if e then -1 else 1))
def localUnit (e:Bool) (a:ℂ) := if e then a⁻¹ else a
theorem chi_signed (e:Bool) (j:Fin d) (t:Vec d) :
    chi (signedRow e (some j)) t=localUnit e (t j) := by
  unfold chi signedRow
  rw [Finset.prod_eq_single j]
  · cases e <;>simp [Pi.single_apply,localUnit]
  · intro k _ ne; simp [Pi.single_apply,ne]
  · simp

/-- At every actual boundary germ transverse to its vanishing coordinate
hyperplanes, the torus functions are units times the exact signed coordinate
monomials. The logarithmic map obtained lands in the original W, not merely
in its affine or topological closure. -/
theorem transverse_boundary (fiber:FiberModel V R W) (s:Fin n→Bool)
    (C:Fin n→Option (Fin d)) (π:Fin d→Fin n) (h:Vec d→Vec n) (p:Vec d)
    (ha:AnalyticAt ℂ h p) (on:∀ᶠ z in 𝓝 p,h z∈chartVar W s)
    (zero:∀j,h p (π j)=0)
    (label:∀i j,C i=some j→i=π j)
    (live:∀i,C i=none→h p i≠0)
    (reg:Function.Injective (fderiv ℂ (fun z=>h z∘π) p)) :
    ∃(f:Vec d→Vec n)(u:Fin n→Vec d→ℂ),
      (∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
      ∀ᶠ t in 𝓝 (0:Vec d),Torus t→ (∃w∈W,w.2=f t) ∧
        ∀i,f t i=u i t*monMap (fun i=>signedRow (s i) (C i)) t i := by
  classical
  let m (z:Vec d):Vec d:=h z∘π
  have am:AnalyticAt ℂ m p:=analyticAt_pi_iff.mpr fun j=>analyticAt_pi_iff.mp ha (π j)
  obtain ⟨g,ag,left,right⟩:=analytic_inverse_germ am reg
  have m0:m p=0:=funext zero
  rw [m0] at ag right
  have gp:g 0=p:=m0 ▸ left.self_of_nhds
  let a (i:Fin n) (t:Vec d):=h (g t) i
  have ad (i):AnalyticAt ℂ (a i) 0:=(gp.symm ▸ analyticAt_pi_iff.mp ha i).comp ag
  let f (t:Vec d):Vec n:=flip s (h (g t))
  let u (i:Fin n) (t:Vec d):=if C i=none then localUnit (s i) (a i t) else 1
  have hu (i):AnalyticAt ℂ (u i) 0 ∧ u i 0≠0:=by
    by_cases no:C i=none
    · have an:a i 0≠0:=by change h (g 0) i≠0;rw [gp];exact live i no
      cases e:s i
      · simpa only [u,no,if_pos,localUnit,e,Bool.false_eq_true,ite_false] using And.intro (ad i) an
      simpa only [u,no,if_pos,localUnit,e,ite_true,Pi.inv_def] using And.intro ((ad i).inv an) (inv_ne_zero an)
    simp only [u,no,if_neg,not_false_eq_true,one_ne_zero];exact ⟨analyticAt_const,by simp⟩
  have non (i):∀ᶠ t in 𝓝 (0:Vec d),C i=none→a i t≠0:=by
    by_cases e:C i=none
    · have nz:a i 0≠0:=by simpa only [a,gp] using live i e
      exact ((ad i).continuousAt.tendsto.eventually_ne nz).mono fun _ h _=>h
    exact Eventually.of_forall fun _ h=>(e h).elim
  have gn:Tendsto g (𝓝 (0:Vec d)) (𝓝 p):=gp ▸ ag.continuousAt.tendsto
  refine ⟨f,u,fun i=>(hu i).1,fun i=>(hu i).2,?_⟩
  filter_upwards [right,gn.eventually on,eventually_all.mpr non] with t eq inside nz tt
  have tt':Torus (h (g t)):=by
    intro i;cases e:C i with
    | none=>exact nz i e
    | some j=>rw [label i j e];change m (g t) j≠0;rw [eq];exact tt j
  obtain ⟨w,⟨v,hv,rfl⟩,ef⟩:=(actual_trace fiber s tt').mp inside
  refine ⟨⟨v,hv,?_⟩,?_⟩
  · change v.2=flip s (h (g t));rw [←ef,flip_twice]
  intro i;cases e:C i with
  | none=>change localUnit (s i) (a i t)=_*_
          simp [u,e,monMap,signedRow,chi]
  | some j=>
    have e':a i t=t j:=by change h (g t) i=t j;rw [label i j e];exact congrFun eq j
    change localUnit (s i) (a i t)=_*chi _ t
    rw [e'];simp only [e,u,Option.some_ne_none,ite_false,one_mul,chi_signed]

end EAC.ResultI.Toric16
end
