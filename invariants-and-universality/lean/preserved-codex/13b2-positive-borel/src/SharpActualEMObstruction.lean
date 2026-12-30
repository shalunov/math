import SharpActualEMBlockGap
import SharpActualEMThinTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I J P H : V.obj → Prop} {β A γ w : V.obj}

/-- A single subclass for all marks and all proposed witnesses, including
arbitrary new bounds and diagrams chosen after the subclass is known. -/
def sharpEMOmissions (V : ZFCModel.{0}) (H : V.obj → Prop) : Prop :=
  ∀ A w, longBlocks V (sharpEMWordPoint V A w) →
    longBlocks V (fun i => sharpEMWordPoint V A w i ∧ ¬ H i)

theorem sharp_actual_em_omissions (tail : forcingTail V I J P β) :
    ∃ H : V.obj → Prop, (∀ i, H i → J i) ∧ forcingTail V I H P β ∧ sharpEMOmissions V H := by
  have gap (r : V.obj) : ∃ h, V.Ordinal r → V.Ordinal h ∧ V.mem r h ∧ ∀ A γ σ τ L R,
      V.sub A r → V.mem γ r →
      longBlocks V (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R)) →
      sharpEMInterval V (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L R)) r r h := by
    by_cases orr : V.Ordinal r
    · obtain ⟨h,hh⟩ := sharp_actual_em_block_gap orr
      exact ⟨h,fun _ => hh⟩
    exact ⟨r,fun o => (orr o).elim⟩
  let h := fun r => Classical.choose (gap r)
  have data (r : V.obj) := Classical.choose_spec (gap r)
  obtain ⟨H,R,sub,thin,ro,cof,avoid⟩ := sharp_actual_em_reserve tail h
    (fun r o => ⟨(data _ o).1,(data _ o).2.1⟩)
  refine ⟨H,sub,thin,?_⟩
  intro A w big
  obtain ⟨i,pi,_⟩ := sharp_actual_em_receiver_cofinal V.omega_ord big _ V.omega_ord
  obtain ⟨γ,d,k,e,σ,τ,L,D,a,W,U,g,F,K,T,Z,α,Y,rfl,rfl,rfl,rfl,rows⟩ := pi
  let w := sharpEMWordWitness V γ σ τ L D
  have atI : sharpEMWordPoint V A w i :=
    sharp_actual_em_word_rows_iff.mpr ⟨_,_,_,_,_,_,_,_,_,_,rows⟩
  have ord (j) (pj : sharpEMWordPoint V A w j) :=
    (sharp_actual_em_point_above (sharp_actual_em_word_point_left pj)).2.2.1
  obtain ⟨og,ag,_⟩ := sharp_actual_em_point_above (sharp_actual_em_word_point_left atI)
  have above (k) (ok : V.Ordinal k) : ∃ r, (R r ∧ V.mem γ r) ∧ V.mem k r := by
    obtain ⟨r,rr,gr,kr⟩ := sharp_actual_em_receiver_above_two ro cof og ok
    exact ⟨r,⟨rr,gr⟩,kr⟩
  have cover (r) (rr : R r ∧ V.mem γ r) :
      V.Ordinal r ∧ V.Ordinal r ∧ V.sub r r ∧ sharpEMInterval V (sharpEMWordPoint V A w) r r (h r) := by
    have orr := ro _ rr.1
    exact ⟨orr,orr,fun _ u => u,(data _ orr).2.2 _ _ _ _ _ _
      (fun _ u => orr.1 _ rr.2 _ (ag _ u)) rr.2 big⟩
  have sparse := sharp_actual_em_interval_blocks (h := id) (t := h) ord above cover
  intro d k od ok
  obtain ⟨f,X,m,each,inc⟩ := sparse d k od ok
  refine ⟨f,X,m,?_,inc⟩
  intro a ad
  obtain ⟨⟨pa,r,rr,ra,ah⟩,ka⟩ := each _ ad
  exact ⟨⟨pa,avoid r _ rr.1 ra ah⟩,ka⟩

theorem sharpEMOmissions.no_cover (miss : sharpEMOmissions V H)
    (blocks : longBlocks V (sharpEMWordPoint V A w)) :
    ¬ ∃ k, V.Ordinal k ∧ ∀ i, sharpEMWordPoint V A w i → V.mem k i → H i := by
  rintro ⟨k,ok,cover⟩
  obtain ⟨i,⟨pi,out⟩,ki⟩ := sharp_actual_em_receiver_cofinal ok (miss _ _ blocks) k ok
  exact out (cover _ pi ki)

theorem sharpEMOmissions.no_candidate (miss : sharpEMOmissions V H)
    (facts : SharpEMCandidateFacts V A γ w) :
    ¬ ∀ i, sharpEMWordPoint V A w i → H i :=
  fun sub => miss.no_cover facts.blocks ⟨γ,facts.bound,fun i pi _ => sub i pi⟩

end IU13B2.Dyadic.InternalTree.Loom
