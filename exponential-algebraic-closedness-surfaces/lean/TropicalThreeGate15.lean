module
public import TropicalEnvelopeThree15
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.StrictCone
variable {k:ℕ}

theorem goodCone_rational_three_space {X:Set (Vec (k+3))} {V W:Set (Point (k+3))} {R}
    (fib:FiberModel V R W) (hx:InitialComponent V X) (ft:FiberTest W X)
    (P:Rows k (k+3)) (ind:Indep P) (ann:Annihilates X P):GoodDirection W X:=by
  classical
  let H:=Submodule.span ℂ X
  have inside:H≤(integralRows P).ker:=Submodule.span_le.mpr (fun x h=> (integralRows_apply P x).trans (ann x h))
  by_cases full:∀a:Row (k+3),(∀x∈H,lin a x=0)→∀z∈(integralRows P).ker,lin a z=0
  · exact goodDirection_envelope_three fib hx H (finrank_span_lower hx.2.2.2.1) le_rfl P ind inside full
      (proper_annihilator_quotient fib ft P ind (by omega) ann)
  · push Not at full
    obtain ⟨a,az,z,pz,nz⟩:=full
    have pi := extend_row_independent P ind a z ((integralRows_apply P z).symm.trans pz) nz
    apply (ordinary_rational_plane fib hx ft (Fin.cons a P) pi ?_).1
    intro x hx'
    funext j;cases j using Fin.cases with
    | zero => exact az _ (Submodule.subset_span hx')
    | succ j => exact congrFun (ann x hx') j

end EAC.ResultI.StrictCone
end
