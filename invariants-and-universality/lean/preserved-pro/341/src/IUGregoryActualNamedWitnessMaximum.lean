import IUGregoryActualNamedWitnessMix
import IUGregoryActualPosetDecidingAntichain

namespace InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe witnessPosetU
variable {P : Type witnessPosetU} [Preorder P]

theorem posetRO_actual_witness_maximum (V : ℕ→ℕ→PosetRO P) (c : EnumerationTest) :
    ∃ W : DigitPartition (PosetRO P),
      enumerationBooleanValue (joinedWitnessName V W) c =
        ⨆ Y : DigitPartition (PosetRO P),enumerationBooleanValue (joinedWitnessName V Y) c := by
  classical
  let Phi (W : DigitPartition (PosetRO P)) := enumerationBooleanValue (joinedWitnessName V W) c
  let U : PosetRO P := ⨆ W : DigitPartition (PosetRO P),Phi W
  let D (p : P) := p∈roSet Uᶜ ∨ ∃ W : DigitPartition (PosetRO P),p∈roSet (Phi W)
  have dense : SparseNames.DenseBelow D := by
    intro p
    by_cases h : ∃ q≤p,∃ W : DigitPartition (PosetRO P),q∈roSet (Phi W)
    · obtain ⟨q,hq,W,hW⟩ := h
      exact ⟨q,hq,Or.inr ⟨W,hW⟩⟩
    · refine ⟨p,le_rfl,Or.inl ((lower_mem_hnot _ _).2 ?_)⟩
      intro q hq hu
      obtain ⟨r,hr,W,hW⟩ := (roSet_iSup_any _ _).mp hu q le_rfl
      exact h ⟨r,hr.trans hq,W,hW⟩
  obtain ⟨A,good,anti,cover⟩ := SparseNames.exists_deciding_antichain D dense
  let a (i : A) := condition i.val
  have discs (i j : A) (h : i≠j) : Disjoint (a i) (a j) :=
    condition_disjoint_of_incompatible (anti i.property j.property (fun e=>h (Subtype.ext e)))
  have tops : (⨆ i : A,a i)=⊤ := by
    apply top_unique
    intro p _
    apply (roSet_iSup_any _ _).mpr
    intro q hq
    obtain ⟨d,hd,r,hrq,hrd⟩ := cover q
    exact ⟨r,hrq,⟨d,hd⟩,(condition_le_iff _ _).mp (condition_mono hrd)⟩
  let W (i : A) : DigitPartition (PosetRO P) :=
    if h : ∃ Y : DigitPartition (PosetRO P),i.val∈roSet (Phi Y) then h.choose
    else zeroDigitPartition
  have decide (i : A) (h : ∃ Y : DigitPartition (PosetRO P),i.val∈roSet (Phi Y)) :
      a i≤Phi (W i) := by
    apply (condition_le_iff _ _).mpr
    change i.val∈roSet (Phi (if hh : ∃ Y : DigitPartition (PosetRO P),
      i.val∈roSet (Phi Y) then hh.choose else zeroDigitPartition))
    rw [dite_eq_left h]
    exact h.choose_spec
  let M := mixDigitPartitions a W tops discs
  have le : U≤Phi M := by
    intro p hp
    apply (regularize_roSet _ _).mp
    intro q hq
    obtain ⟨d,hd,r,hrq,hrd⟩ := cover q
    have hrU := (U : LowerSet P).lower (hrq.trans hq) hp
    rcases good d hd with neg|pos
    · exact (((lower_mem_hnot _ _).mp neg) r hrd hrU).elim
    · let j : A := ⟨d,hd⟩
      have hA : a j≤Phi M := calc
        a j ≤ a j⊓Phi (W j) := le_inf le_rfl (decide j pos)
        _ = a j⊓Phi M := (joinedWitness_mix_cut a W tops discs V j c).symm
        _ ≤ Phi M := inf_le_right
      exact ⟨r,hrq,(condition_le_iff _ _).mp ((condition_mono hrd).trans hA)⟩
  exact ⟨M,le_antisymm (le_iSup Phi M) le⟩

end InvariantsUniversality.GregoryCollapse.NamedClosedWitness
