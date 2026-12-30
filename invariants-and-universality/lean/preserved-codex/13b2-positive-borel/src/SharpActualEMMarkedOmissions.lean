import SharpActualEMObstruction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ β B x α X R f T u w : V.obj} {H J : V.obj → Prop}

theorem sharpEMOmissions.subset (miss : sharpEMOmissions V J)
    (sub : ∀ i, H i → J i) : sharpEMOmissions V H := by
  intro A w big d k od ok
  obtain ⟨F,X,m,pts,inc⟩ := miss _ _ big d k od ok
  exact ⟨F,X,m,fun i id' => by
    obtain ⟨⟨p,no⟩,ki⟩ := pts _ id'
    exact ⟨⟨p,fun h => no (sub _ h)⟩,ki⟩,inc⟩

/-- On an admissible tail with these omissions, even a successful Silver
validation cannot be explained by putting its word class in that tail. -/
theorem sharpEMOmissions.silver (miss : sharpEMOmissions V H) {y : V.obj}
    (ok : silverAt V sharpEMTheta x y) :
    ∃ A w, ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
      (¬ sharpEMBoundedMark V x ∧ y = V.ordered A w ∧ sharpEMCodes V A x)) ∧
      sharpEMCheck V A w ∧ longBlocks V (fun i => sharpEMWordPoint V A w i ∧ ¬ H i) := by
  have valid := (sharp_actual_em_validation V x y).mp
    ((sharp_actual_em_silver_at V sharpEMValidator x y).mp ok)
  rcases valid with ⟨bx,check⟩|⟨bx,A,w,eq,codes,check⟩
  · exact ⟨x,y,.inl ⟨bx,rfl,rfl⟩,check,miss _ _ check.2.1⟩
  · exact ⟨A,w,.inr ⟨bx,eq,codes⟩,check,miss _ _ check.2.1⟩

/-- Starting with precisely the marked receiver's inputs, keep its
mark, coding data and cutoff fixed. K is again an admissible input.
H is the subtail of K produced by the original construction. For each
size bound the very same witness has a large intersection with H and
has arbitrarily long blocks wholly outside K. -/
theorem sharp_actual_em_marked_omissions (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ∃ K : V.obj → Prop, (∀ i, K i → J i) ∧
      forcingTail V (sharpLiteralConstructible V B) K (fun z => z = B) β ∧ sharpEMOmissions V K ∧
      ∃ A γ, ∃ H : V.obj → Prop, V.Ordinal γ ∧ V.sub β γ ∧ V.sub A γ ∧
        (∀ i, H i → K i) ∧ forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ ∧
        groundGood V A H ∧ sharpEMOmissions V H ∧
        ∀ N, ∃ σ L Y y, let w := sharpEMWordWitness V γ σ σ L L
          let P := sharpEMWordPoint V A w
          ((sharpEMBoundedMark V x ∧ A = x ∧ y = w) ∨
           (¬ sharpEMBoundedMark V x ∧ A = B ∧ y = V.ordered B w ∧ sharpEMCodes V B x)) ∧
          SharpEMCandidateFacts V A γ w ∧
          (¬ V.AtMost Y N) ∧ (∀ i, V.mem i Y → H i ∧ P i) ∧
          longBlocks V (fun i => P i ∧ ¬ K i) ∧
          ∀ G : SharpEMDecoder V, silverAt V sharpEMTheta x y ↔ sharpEMRemaining G A P H := by
  obtain ⟨K,sub,thin,miss⟩ := sharp_actual_em_omissions tail
  obtain ⟨A,γ,H,og,bg,ag,hk,h,g,joint⟩ := sharp_actual_em_silver_joint m hx thin
  refine ⟨K,sub,thin,miss,A,γ,H,og,bg,ag,hk,h,g,miss.subset hk,fun N => ?_⟩
  obtain ⟨σ,L,Y,y,cases,facts,large,each,_,rest⟩ := joint N
  exact ⟨σ,L,Y,y,cases,facts,large,each,miss _ _ facts.blocks,rest⟩

/-- Negation of the proposed universal choice principle in every model
already supplying the given marked instance. No universal existence of
such models is presumed. -/
theorem sharp_actual_em_no_whole_choice (m : Marked V α X R β f B T u x)
    (hx : sharpLiteralConstructible V B x)
    (tail : forcingTail V (sharpLiteralConstructible V B) J (fun z => z = B) β) :
    ¬ ∀ K : V.obj → Prop, Marked V α X R β f B T u x → sharpLiteralConstructible V B x →
        forcingTail V (sharpLiteralConstructible V B) K (fun z => z = B) β →
        ∃ A γ w, SharpEMCandidateFacts V A γ w ∧
          ∃ k, V.Ordinal k ∧ ∀ i, sharpEMWordPoint V A w i → V.mem k i → K i := by
  intro choose
  obtain ⟨K,_,thin,miss⟩ := sharp_actual_em_omissions tail
  obtain ⟨A,γ,w,facts,cover⟩ := choose K m hx thin
  exact miss.no_cover facts.blocks cover

end IU13B2.Dyadic.InternalTree.Loom
