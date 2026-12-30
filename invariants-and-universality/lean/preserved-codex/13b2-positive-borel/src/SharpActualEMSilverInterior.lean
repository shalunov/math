import SharpActualEMInterior
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {β B x α X R f T v : V.obj}

/-- One candidate for all internal lengths and all positions. The cap
block length is provided first. Tuples and assignments are constructed,
not universally prescribed. The final equivalence retains the missing
tests on arbitrary tuples. -/
theorem sharp_actual_em_silver_interior (m : Marked V α X R β f B T v x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ H : V.obj → Prop, V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧
      (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧
      ∀ r, V.Ordinal r → ∃ σ D L Y Z u F a y,
        let w := sharpEMWordWitness V γ σ σ D D
        let P := sharpEMWordPoint V A w
        ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
         (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        SharpEMCandidateFacts V A γ w ∧ SharpEMJointWindow V A P H γ V.omega r L Y Z u F a ∧
        (∀ l, V.mem l r → ∀ U O C E S, sharpEMCutFrame V A (V.app F l) U O C E S →
          ∀ n k, V.mem n V.omega → V.mem k n →
            sharpEMInterior V A P H (V.app F l) n k U O S) ∧
        ∀ G : SharpEMDecoder V, silverAt V sharpEMTheta x y ↔
          sharpEMUncovered G A P H γ V.omega Y Z u := by
  obtain ⟨A,γ,H,og,bg,ag,hj,h,g,joint⟩ := sharp_actual_em_silver_window m hx tail
  obtain ⟨L,test⟩ := sharp_actual_em_interior_bound ag h
  refine ⟨A,γ,H,og,bg,ag,hj,h,g,fun r or' => ?_⟩
  obtain ⟨σ,D,Y,Z,u,F,a,y,cases,facts,win,rest⟩ := joint γ V.omega r L og V.omega_ord or'
  exact ⟨σ,D,L,Y,Z,u,F,a,y,cases,facts,win,test _ _ _ _ _ _ _ _ win,rest⟩

end IU13B2.Dyadic.InternalTree.Loom
