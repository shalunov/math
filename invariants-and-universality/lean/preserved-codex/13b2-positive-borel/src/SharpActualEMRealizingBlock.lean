import SharpActualEMRealizingLevel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {H : V.obj → Prop}

/-- The selected points above k retain a single common realizing cap
and its actual marked level. Both the points and the cap are accumulation
points of the original tail. -/
theorem sharp_actual_em_realizing_block (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    {k d : V.obj} (ok : V.Ordinal k) (od : V.Ordinal d) :
    ∃ σ L F a W, SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ σ L L) ∧
      V.Map F d a ∧ sharpEMAccum V H a ∧
      (∀ h, V.mem h d → V.mem k (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
        sharpEMRealizingLevel V A γ σ σ L L (V.app F h) a W) ∧
      ∀ h l, V.mem h d → V.mem l d → V.mem h l → V.mem (V.app F h) (V.app F l) := by
  obtain ⟨N,split⟩ := sharp_actual_em_split od od
  have blocks := sharp_actual_em_accum_blocks (fun _ h => (tail.ord _ h).1) tail.blocks
  have high := sharp_actual_em_high_blocks (fun _ h => h.1) blocks ok
  obtain ⟨σ,L,X,a,W,big,⟨ha,_⟩,facts,pts⟩ := sharp_actual_em_joint_rows og ag
    (fun _ h => sharp_actual_em_accum_ord tail h.1) (fun _ h => sharp_actual_em_accum_limit h.1)
    high N
  have xa : V.sub X a := fun _ h => (pts _ h).2.1
  obtain ⟨_,F,_,_,fm,inc,_⟩ := split X a ha.1 xa big
  have fa : V.Map F d a := ⟨fm.1,fun h hd => ⟨xa _ (fm.2 _ hd).1,(fm.2 _ hd).2⟩⟩
  refine ⟨σ,L,F,a,W,facts,fa,ha,?_,inc⟩
  intro h hd
  obtain ⟨⟨acc,above⟩,_,_,_,_,_,_,_,_,rows,_⟩ := pts _ (fm.2 _ hd).1
  exact ⟨above,acc,_,_,_,_,_,_,_,_,rows⟩

end IU13B2.Dyadic.InternalTree.Loom
