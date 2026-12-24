import IUEndCompactPairTree

open Set Function Filter Topology
open scoped Classical Topology
namespace InvariantsUniversality.Chapter18
noncomputable section

abbrev EndCompactSpike := ℕ→Bool
abbrev EndCompactWitness := ℕ→ℕ→Bool

def endCompactSpike (n : ℕ) : EndCompactSpike :=
  fun k=>decide (k=n)

theorem endCompactSpike_truth (n k : ℕ) :
    endCompactSpike n k = true ↔ k=n := by simp [endCompactSpike]

theorem endCompactSpike_embedding : IsEmbedding endCompactSpike := by
  have c : Continuous endCompactSpike := continuous_of_discreteTopology
  refine ⟨?_,?_⟩
  · refine isInducing_iff_nhds.2 fun x=>?_ 
    apply le_antisymm
    · exact Filter.map_le_iff_le_comap.1 (c.continuousAt (x:=x))
    · rw [nhds_discrete ℕ]
      apply Filter.le_pure_iff.2
      refine mem_comap.2 ⟨{w : EndCompactSpike | w x=true},?_ ,?_⟩
      · have cc : Continuous (fun w : EndCompactSpike=>w x) := continuous_apply x
        exact ((isOpen_discrete ({true} : Set Bool)).preimage cc).mem_nhds
          ((endCompactSpike_truth x x).2 rfl)
      · intro y hy
        exact (endCompactSpike_truth y x).1 hy |>.symm
  · intro x y h
    exact (endCompactSpike_truth y x).1 ((congrFun h x).symm.trans ((endCompactSpike_truth x x).2 rfl))

def endCompactAugment (x : EndCompactBranch×(ℕ→ℕ)) : EndCompactBranch×EndCompactWitness :=
  (x.1,fun k=>endCompactSpike (x.2 k))

theorem endCompactAugment_embedding : IsEmbedding endCompactAugment :=
  IsEmbedding.id.prodMap (IsEmbedding.piMap (fun _ : ℕ=>endCompactSpike_embedding))

/-- The bound at coordinate k applies to every k+1 selected distinct
nodes below a common finite depth.  Its bounded witness is a finite
disjunction of individual marker bits. -/
def EndCompactDepthCap (w : EndCompactWitness) (u : EndCompactBankSpace) : Prop :=
  ∀ (k r : ℕ) (s : Fin (k+1) ↪ EndCompactNode),
    (∀ i,(s i).length≤r ∧ u (s i)=true) →
      ∃ l : Fin (r+1),w k l.val=true

def EndCompactNodeIsOn (p : EndCompactBranch) (u : EndCompactBankSpace) : Prop :=
  ∀ t,u t=true→endCompactWord p t.length=t

theorem endCompact_depthCap_closed :
    IsClosed {q : EndCompactWitness×EndCompactBankSpace | EndCompactDepthCap q.1 q.2} := by
  have e : {q : EndCompactWitness×EndCompactBankSpace | EndCompactDepthCap q.1 q.2} =
      ⋂ (k : ℕ) (r : ℕ) (s : Fin (k+1) ↪ EndCompactNode),
        if ∀ i,(s i).length≤r then
          (⋃ i : Fin (k+1),{q : EndCompactWitness×EndCompactBankSpace | q.2 (s i)=false}) ∪
          (⋃ l : Fin (r+1),{q : EndCompactWitness×EndCompactBankSpace | q.1 k l.val=true})
        else Set.univ := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h k r s
      split
      · rename_i bound
        by_cases h₀ : ∀ i,q.2 (s i)=true
        · obtain ⟨l,hl⟩ := h k r s (fun i=>⟨bound i,h₀ i⟩)
          exact Or.inr (mem_iUnion.2 ⟨l,hl⟩)
        · push Not at h₀
          obtain ⟨i,hi⟩ := h₀
          exact Or.inl (mem_iUnion.2 ⟨i,Bool.eq_false_of_not_eq_true hi⟩)
      · exact mem_univ _
    · intro h k r s pick
      have hh := h k r s
      rw [ite_eq_left (fun i=>(pick i).1)] at hh
      rcases hh with left|right
      · obtain ⟨i,hi⟩ := mem_iUnion.1 left
        have e : true=false := (pick i).2.symm.trans hi
        cases e
      · obtain ⟨l,hl⟩ := mem_iUnion.1 right
        exact ⟨l,hl⟩
  rw [e]
  refine isClosed_iInter fun k=>isClosed_iInter fun r=>isClosed_iInter fun s=>?_
  split
  · apply IsClosed.union
    · apply isClosed_iUnion_of_finite
      intro i
      have cc : Continuous (fun q : EndCompactWitness×EndCompactBankSpace=>q.2 (s i)) :=
        (continuous_apply (s i)).comp continuous_snd
      exact (isClosed_singleton (x:=false)).preimage cc
    · apply isClosed_iUnion_of_finite
      intro l
      have cc : Continuous (fun q : EndCompactWitness×EndCompactBankSpace=>q.1 k l.val) :=
        (continuous_apply l.val).comp ((continuous_apply k).comp continuous_fst)
      exact (isClosed_singleton (x:=true)).preimage cc
  · exact isClosed_univ

theorem endCompact_branchContainment_closed :
    IsClosed {q : EndCompactBranch×EndCompactBankSpace | EndCompactNodeIsOn q.1 q.2} := by
  have e : {q : EndCompactBranch×EndCompactBankSpace | EndCompactNodeIsOn q.1 q.2} =
      ⋂ t : EndCompactNode,
        {q : EndCompactBranch×EndCompactBankSpace | q.2 t=false} ∪
        {q : EndCompactBranch×EndCompactBankSpace | endCompactWord q.1 t.length=t} := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h t
      cases eq : q.2 t with
      | false => exact Or.inl eq
      | true => exact Or.inr (h t eq)
    · intro h t th
      rcases h t with hh|hh
      · have e : true=false := th.symm.trans hh
        cases e
      · exact hh
  rw [e]
  apply isClosed_iInter
  intro t
  have cc : Continuous (fun q : EndCompactBranch×EndCompactBankSpace=>q.2 t) :=
    (continuous_apply t).comp continuous_snd
  exact ((isClosed_singleton (x:=false)).preimage cc).union
    ((isClosed_singleton (x:=t)).preimage ((endCompactWord_continuous t.length).comp continuous_fst))

/-- A closed bank of literal rooted prefix sets.  External branch
witnesses are compactified by closing only their spike-marked graph;
all infinite selected branches will force genuine finite spikes. -/
def endCompactBankCarrier (Q : Set (EndCompactBranch×(ℕ→ℕ))) :
    Set (EndCompactBranch×EndCompactWitness×EndCompactBankSpace) :=
  {q | (q.1,q.2.1)∈closure (endCompactAugment '' Q) ∧
    EndCompactNodeIsOn q.1 q.2.2 ∧ EndCompactDepthCap q.2.1 q.2.2}

theorem endCompactBankCarrier_closed (Q : Set (EndCompactBranch×(ℕ→ℕ))) :
    IsClosed (endCompactBankCarrier Q) := by
  have c : Continuous (fun q : EndCompactBranch×EndCompactWitness×EndCompactBankSpace=>(q.1,q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have d : Continuous (fun q : EndCompactBranch×EndCompactWitness×EndCompactBankSpace=>(q.1,q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact (isClosed_closure.preimage c).inter
    ((endCompact_branchContainment_closed.preimage d).inter
      (endCompact_depthCap_closed.preimage continuous_snd))

def endCompactThinnedBank (Q : Set (EndCompactBranch×(ℕ→ℕ))) : Set EndCompactBankSpace :=
  (fun q : EndCompactBranch×EndCompactWitness×EndCompactBankSpace=>q.2.2) '' endCompactBankCarrier Q

def endCompactFullBank (Q : Set (EndCompactBranch×(ℕ→ℕ))) : Set EndCompactBankSpace :=
  endCompactThinnedBank Q ∪ {u | EndCompactAntichain (endCompactReadBank u)}

theorem endCompactFullBank_compact (Q : Set (EndCompactBranch×(ℕ→ℕ))) :
    IsCompact (endCompactFullBank Q) :=
  (((endCompactBankCarrier_closed Q).isCompact).image
    (continuous_snd.comp continuous_snd)).union endCompact_antichain_closed.isCompact

#print axioms endCompactSpike_embedding
#print axioms endCompactFullBank_compact
end
end InvariantsUniversality.Chapter18
