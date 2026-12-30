import SharpActualEMDepth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ : V.obj} {H : V.obj → Prop}

/-- Thin the tail above k while keeping its original cutoff γ. Each
accumulation point of this thinner tail is strictly above k and remains
an accumulation point of the original tail. -/
theorem sharp_actual_em_accum_high (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    {k d : V.obj} (ok : V.Ordinal k) (od : V.Ordinal d) :
    ∃ σ L F a, let w := sharpEMWordWitness V γ σ σ L L
      SharpEMCandidateFacts V A γ w ∧ V.Map F d a ∧
      (∀ h, V.mem h d → V.mem k (V.app F h) ∧ sharpEMAccum V H (V.app F h) ∧
        sharpEMWordPoint V A w (V.app F h)) ∧
      ∀ h l, V.mem h d → V.mem l d → V.mem h l → V.mem (V.app F h) (V.app F l) := by
  have blocks := sharp_actual_em_high_blocks (fun _ ht => (tail.ord _ ht).1) tail.blocks ok
  have high := sharp_actual_em_thin_tail tail (fun _ h => h.1) blocks
  obtain ⟨σ,L,F,a,facts,fm,pts,inc⟩ := sharp_actual_em_accum_selection og ag high od
  refine ⟨σ,L,F,a,facts,fm,fun h hd => ?_,inc⟩
  obtain ⟨⟨oh,wh,cof⟩,point⟩ := pts _ hd
  obtain ⟨x,⟨_,kx⟩,_,xh⟩ := cof _ wh
  refine ⟨oh.1 _ xh _ kx,⟨oh,wh,?_⟩,point⟩
  intro b bh
  obtain ⟨y,⟨hy,_⟩,by',yh⟩ := cof _ bh
  exact ⟨y,hy,by',yh⟩

end IU13B2.Dyadic.InternalTree.Loom
