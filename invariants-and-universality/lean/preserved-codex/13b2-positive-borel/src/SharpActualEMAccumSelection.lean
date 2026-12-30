import SharpActualEMAccumBlocks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ i : V.obj} {J : V.obj → Prop}

theorem sharp_actual_em_accum_limit (h : sharpEMAccum V J i) :
    ¬ ∃ z, V.mem z i ∧ i = V.succ z := by
  rintro ⟨z,zi,e⟩
  obtain ⟨x,_,zx,xi⟩ := h.2.2 _ zi
  have tr := h.1.2.1 _ xi
  rw [e] at xi
  rcases (V.mem_succ _ _).mp xi with xz|rfl
  · exact IU16410.not_self V _ (tr _ zx _ xz)
  · exact IU16410.not_self V _ zx

theorem sharp_actual_em_accum_ord
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    (h : sharpEMAccum V J i) : V.Ordinal i ∧ V.mem γ i := by
  obtain ⟨x,jx,_,xi⟩ := h.2.2 _ h.2.1
  exact ⟨h.1,h.1.1 _ xi _ (tail.ord _ jx).2⟩

/-- Select a single word witness for all entries of an internal
increasing block of accumulation points of the given tail. -/
theorem sharp_actual_em_accum_selection (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) γ)
    {d : V.obj} (od : V.Ordinal d) :
    ∃ σ L F a, let w := sharpEMWordWitness V γ σ σ L L
      SharpEMCandidateFacts V A γ w ∧ V.Map F d a ∧
      (∀ h, V.mem h d → sharpEMAccum V J (V.app F h) ∧ sharpEMWordPoint V A w (V.app F h)) ∧
      ∀ h l, V.mem h d → V.mem l d → V.mem h l → V.mem (V.app F h) (V.app F l) := by
  obtain ⟨N,split⟩ := sharp_actual_em_split od od
  have blocks := sharp_actual_em_accum_blocks (fun _ h => (tail.ord _ h).1) tail.blocks
  obtain ⟨σ,L,X,a,W,big,ha,facts,pts⟩ := sharp_actual_em_joint_rows og ag
    (fun _ h => sharp_actual_em_accum_ord tail h) (fun _ h => sharp_actual_em_accum_limit h)
    blocks N
  have xa : V.sub X a := fun _ h => (pts _ h).2.1
  obtain ⟨_,F,_,_,fm,inc,_⟩ := split X a ha.1 xa big
  have fa : V.Map F d a := ⟨fm.1,fun h hd => ⟨xa _ (fm.2 _ hd).1,(fm.2 _ hd).2⟩⟩
  refine ⟨σ,L,F,a,facts,fa,?_,inc⟩
  intro h hd
  obtain ⟨acc,_,_,_,_,_,_,_,_,rows,_⟩ := pts _ (fm.2 _ hd).1
  exact ⟨acc,sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
