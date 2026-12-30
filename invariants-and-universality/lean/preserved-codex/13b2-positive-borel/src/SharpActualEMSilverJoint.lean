import B2IndexedSupply
import SharpActualEMResidual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ β B x α X R f T u w : V.obj} {J : V.obj → Prop}

theorem SharpEMCandidateFacts.remaining (h : SharpEMCandidateFacts V A γ w)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (G : SharpEMDecoder V) :
    sharpEMCheck V A w ↔ sharpEMRemaining G A (sharpEMWordPoint V A w) J :=
  h.check.trans ((h.selectors_iff G).trans
    (sharp_actual_em_residual G h.bound h.mark tail (fun _ hi => (h.points _ hi).1)))

/-- The mark and improved tail are fixed before specifying the size.
There is no exchange of the choice of witness with the size bound. -/
theorem sharp_actual_em_silver_joint (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ A γ, ∃ (H : V.obj → Prop), V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧
      (∀ i, H i → J i) ∧
      forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
      groundGood V A H ∧
      ∀ N, ∃ σ L Y y, let w := sharpEMWordWitness V γ σ σ L L
        let P := sharpEMWordPoint V A w
        ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
         (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
        SharpEMCandidateFacts V A γ w ∧
        (¬ V.AtMost Y N) ∧ (∀ i, V.mem i Y → H i ∧ P i) ∧
        (∀ G : SharpEMDecoder V, ∀ i j, H i → H j → V.mem i j → ∀ K W O Q C E S D F U,
          sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A j W Q D F U →
            sharpEMNegativeClosed G K W Q U) ∧
        ∀ G : SharpEMDecoder V, silverAt V sharpEMTheta x y ↔ sharpEMRemaining G A P H := by
  by_cases bx : sharpEMBoundedMark V x
  · obtain ⟨γ,og,bg,xg,h⟩ := sharp_actual_em_bounded_tail m hx tail bx
    refine ⟨x,γ,_,og,bg,xg,fun _ h => h.1,h,sharp_actual_em_tail_ground og xg h,fun N => ?_⟩
    obtain ⟨σ,L,Y,big,each,facts⟩ := sharp_actual_em_joint_points og xg h.ord
      (fun _ => sharp_actual_em_inner_limits h) h.blocks N
    let w := sharpEMWordWitness V γ σ σ L L
    exact ⟨σ,L,Y,w,.inl ⟨bx,rfl,rfl⟩,facts,big,each,
      fun G i j hi hj ij _ _ _ _ _ _ _ _ _ _ c d =>
        sharp_actual_em_tail_closed og xg h G hi hj ij c d,
      fun G => (sharp_actual_em_silver_at V sharpEMValidator x w).trans
        ((sharp_actual_em_validator_bounded bx).trans (facts.remaining h G))⟩
  have ob := m.addresses.ord
  have bb := m.bounded
  refine ⟨B,β,J,ob,fun _ h => h,bb,fun _ h => h,tail,
    sharp_actual_em_tail_ground ob bb tail,fun N => ?_⟩
  obtain ⟨σ,L,Y,big,each,facts⟩ := sharp_actual_em_joint_points ob bb tail.ord
    (fun _ => sharp_actual_em_inner_limits tail) tail.blocks N
  let w := sharpEMWordWitness V β σ σ L L
  exact ⟨σ,L,Y,V.ordered B w,.inr ⟨bx,rfl,rfl,sharp_actual_em_marked_codes m⟩,facts,big,each,
    fun G i j hi hj ij _ _ _ _ _ _ _ _ _ _ c d =>
      sharp_actual_em_tail_closed ob bb tail G hi hj ij c d,
    fun G => (sharp_actual_em_silver_at V sharpEMValidator x (V.ordered B w)).trans
      ((sharp_actual_em_coded_iff bx m).trans (facts.remaining tail G))⟩

end IU13B2.Dyadic.InternalTree.Loom
