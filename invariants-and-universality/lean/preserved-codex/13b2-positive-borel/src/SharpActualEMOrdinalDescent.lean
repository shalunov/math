import SharpActualEMEscapeInstance
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 29000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {d A γ σ τ L M i u v j t K O C E S U R N H P W Q D F T X Z B Y J a y : V.obj}

/-- Any escaping selector with a failed ordinal trial has a disappearing
counterexample in the gap above γ at every low realization of the word.
The new counterexample is an ordinal, even if the least failure was not. -/
theorem sharp_actual_em_ordinal_descent (G : SharpEMDecoder V) (dc : V.mem d G.C) :
    ∃ n, V.mem n V.omega ∧ ∀ A γ σ τ L M i u v j t K O C E S U R N H P W Q D F T X Z B Y J a y,
      V.sub A γ →
      sharpEMRealizingLevel V A γ σ τ L M i u U →
      sharpEMRealizingLevel V A γ σ τ L M j t X → V.mem u v → V.mem v j →
      sharpEMCutFrame V A i K O C E S → sharpEMCutFrame V A u U R N H P →
      sharpEMCutFrame V A v W Q D F T → sharpEMCutFrame V A t X Z B Y J →
      sharpEMNegativeClosed G W X Z J →
      V.Map a V.omega K → sharpEMFixedPart V A γ a n →
      sharpEMLeastFailure V W Q T d a y → ¬ V.mem y K →
      (∃ z, V.mem z v ∧ ¬ sharpEMInst V W T d a z) →
      ¬ sharpEMUniversal G d ∧ ∃ x, V.mem γ x ∧ V.mem x i ∧
        ¬ sharpEMInst V U P d a x ∧ sharpEMInst V W T d a x := by
  obtain ⟨n,nw,guard⟩ := sharp_actual_em_guard_transfer G dc
  refine ⟨n,nw,?_⟩
  intro A γ σ τ L M i u v j t K O C E S U R N H P W Q D F T X Z B Y J a y
    ag low high uv vj f g h r cl am fixed fail out ord
  have gi := low.height.1
  have iu := low.height.2.1
  have jt := high.height.2.1
  have iv := h.1.1.1 _ uv _ iu
  have vt := r.1.1.1 _ jt _ vj
  have ki := sharp_actual_em_cut_sub f h iv
  have au := sharp_em_map_widen am (sharp_actual_em_cut_sub f g iu)
  have aw := sharp_em_map_widen am ki
  have ax := sharp_em_map_widen aw (sharp_actual_em_cut_sub h r vt)
  have ik := (sharp_actual_em_history_mark ag f.1.1 gi (sharp_actual_em_order_last f.1.2)).2.2.1
  have vw := (sharp_actual_em_history_mark ag h.1.1 (h.1.1.1 _ iv _ gi)
    (sharp_actual_em_order_last h.1.2)).2.2.1
  obtain ⟨all,same⟩ := guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ low high g r au ax fixed
  have move (x) (xw : V.mem x W) := sharp_actual_em_escape_instance G h r vt cl dc aw xw
  have bad : ∃ x, V.mem x i ∧ ¬ sharpEMInst V U P d a x := by
    obtain ⟨z,zv,no⟩ := ord
    apply Classical.byContradiction
    intro none
    exact no ((move _ (vw _ zv)).mpr (all.mp (fun x xi =>
      Classical.byContradiction fun e => none ⟨x,xi,e⟩) _ ((ord_mem r.1.1 jt).1 _ vj _ zv)))
  obtain ⟨x,xi,no⟩ := bad
  have xk := ik _ xi
  have yes := sharp_actual_em_all_inside f h iv fail out _ xk
  have nx (e : V.mem x (V.succ γ)) : False :=
    no ((same x (.inr e)).mpr ((move _ (ki _ xk)).mp yes))
  have gx : V.mem γ x := by
    rcases f.1.1.2.2 _ _ gi xi with e|lt|gt
    · exact (nx ((V.mem_succ _ _).mpr (.inr e.symm))).elim
    · exact lt
    exact (nx ((V.mem_succ _ _).mpr (.inl gt))).elim
  exact ⟨fun pos => no (sharp_actual_em_universal_inst G g h uv pos au
    (sharp_actual_em_cut_sub f g iu _ xk) yes),x,gx,xi,no,yes⟩
end IU13B2.Dyadic.InternalTree.Loom
