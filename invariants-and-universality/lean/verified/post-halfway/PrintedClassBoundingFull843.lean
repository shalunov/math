import PrintedLargeSparseTreeGame843

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

def endAt (s : TreeII) (D : NatWord) : ℕ := historyEnd (expectedII s D)
def bitsAt (s : TreeII) (D : NatWord) : Word := historyReport (expectedII s D)

theorem endAt_grows {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (D : NatWord) (d : ℕ) :
    endAt s D<endAt s (D++[d]) ∧ d<endAt s (D++[d]) := by
  obtain ⟨h1,h2,_,_⟩ := hs.1 D d
  simpa only [endAt,expectedII_append,historyEnd_step] using And.intro h1 h2

theorem endAt_append {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (D E : NatWord) : endAt s D≤endAt s (D++E) := by
  induction E using List.reverseRecOn with
  | nil => simp
  | append_singleton E d ih =>
    rw [←List.append_assoc]
    exact ih.trans (endAt_grows hs (D++E) d).1.le

theorem bitsAt_append {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (D E : NatWord) (i : ℕ) (hi : i<reportCut (endAt s D)) :
    reportBit (bitsAt s (D++E)) i=reportBit (bitsAt s D) i := by
  induction E using List.reverseRecOn with
  | nil => simp
  | append_singleton E d ih =>
    rw [←List.append_assoc,←ih]
    have b := hs.1 (D++E) d
    have hc : i<reportCut (endAt s (D++E)) :=
      hi.trans_le (reportCut_mono (endAt_append hs _ _))
    simp only [bitsAt,expectedII_append,historyReport_step]
    exact b.2.2.2 i hc

def MissStep (s : TreeII) (D : NatWord) (k d : ℕ) : Prop :=
  ∀ j≤k,∀ l,endAt s D≤l→l<endAt s (D++[d])→
    reportBit (bitsAt s (D++[d])) (nodeIndex (nodeAt j++[l]))=false

def PausedAt (s : TreeII) (D : NatWord) (k : ℕ) : Prop :=
  k<endAt s D ∧ ∀ d,MissStep s D k d

def demandIter (next : NatWord→ℕ) (D : NatWord) : ℕ→NatWord
  | 0 => D
  | n+1 => let E := demandIter next D n; E++[next E]

theorem demandIter_extends (next : NatWord→ℕ) (D : NatWord) (n : ℕ) :
    ∃ E,demandIter next D n=D++E := by
  induction n with
  | zero => exact ⟨[],by simp [demandIter]⟩
  | succ n ih =>
    obtain ⟨E,hE⟩ := ih
    exact ⟨E++[next (demandIter next D n)],by
      nth_rw 1 [demandIter,hE,List.append_assoc]⟩

def demandStream (next : NatWord→ℕ) (D : NatWord) : Baire := fun n=>
  if h : n<D.length then D[n] else next (demandIter next D (n-D.length))

theorem demandStream_prefix (next : NatWord→ℕ) (D : NatWord) (n : ℕ) :
    natPrefix (demandStream next D) (D.length+n)=demandIter next D n := by
  induction n with
  | zero =>
    rw [Nat.add_zero,demandIter]
    refine List.ext_getElem (natPrefix_len _ _) (fun i _ hi=>?_ )
    simp only [natPrefix,List.getElem_ofFn,demandStream,dite_eq_left hi]
  | succ n ih =>
    rw [show D.length+(n+1)=D.length+n+1 by omega,natPrefix_append,ih]
    have hn : ¬D.length+n<D.length := by omega
    simp only [demandStream,dite_eq_right hn,Nat.add_sub_cancel_left,demandIter]

theorem demandIter_end_mono {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (next : NatWord→ℕ) (D : NatWord) (n : ℕ) : endAt s D≤endAt s (demandIter next D n) := by
  obtain ⟨E,hE⟩ := demandIter_extends next D n
  rw [hE]
  exact endAt_append hs _ _

/-- If there is no reachable pause, the least legal demand with a hit at a
fixed initial list of nodes gives one full strategy-following play with
a hit in every late interval, contradicting bounded gaps. -/
theorem winning_tree_pause_reachable {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (D : NatWord) (k : ℕ) : ∃ E,PausedAt s (D++E) k := by
  classical
  by_contra! hn
  let D₀ := D++[k]
  have low₀ : k<endAt s D₀ := (endAt_grows hs D k).2
  have fail (H : NatWord) (hH : ∃ R,H=D₀++R) : ∃ d,¬MissStep s H k d := by
    obtain ⟨R,rfl⟩ := hH
    have low := low₀.trans_le (endAt_append hs D₀ R)
    by_contra! h
    apply hn ([k]++R)
    exact ⟨by simpa only [←List.append_assoc] using low,
      fun d=>by simpa only [←List.append_assoc] using h d⟩
  let next (H : NatWord) := if h : ∃ R,H=D₀++R then (fail H h).choose else 0
  have next_fail (H : NatWord) (h : ∃ R,H=D₀++R) : ¬MissStep s H k (next H) := by
    simp only [next,dite_eq_left h]
    exact (fail H h).choose_spec
  let v := demandStream next D₀
  obtain ⟨S⟩ := hs.2 v
  let P := (List.range (k+1)).map nodeAt
  obtain ⟨gap,_,sparse⟩ := S.sparse_tree P
  obtain ⟨i,hi,_,hmiss⟩ := sparse D₀.length
  let n := i-D₀.length
  let E := demandIter next D₀ n
  have ext : ∃ R,E=D₀++R := demandIter_extends next D₀ n
  have hit := next_fail E ext
  unfold MissStep at hit
  push Not at hit
  obtain ⟨j,hj,l,hlo,hhi,hbit⟩ := hit
  have change_n : D₀.length+n=i := by dsimp [n]; omega
  have ep : natPrefix v i=E := by
    rw [←change_n]
    exact demandStream_prefix next D₀ n
  have ep' : natPrefix v (i+1)=E++[next E] := by
    rw [←change_n,Nat.add_assoc]
    exact demandStream_prefix next D₀ (n+1)
  have ei : S.partition.endpoint i=endAt s E := by
    rw [S.endpoints]
    unfold endAt againstII
    rw [ep]
  have ei' : S.partition.endpoint (i+1)=endAt s (E++[next E]) := by
    rw [S.endpoints]
    unfold endAt againstII
    rw [ep']
  have hstart : k<endAt s E := low₀.trans_le (demandIter_end_mono hs _ _ _)
  have hje : j<S.partition.endpoint (i+1) := by
    rw [ei']
    exact hj.trans_lt (hstart.trans (endAt_grows hs E _).1)
  have hle : l<S.partition.endpoint (i+1) := ei'.symm ▸ hhi
  have hh := S.reported (i+1) (nodeAt j++[l]) (reportCut_covers_successor hje hle)
  have htrue : reportBit (historyReport (againstII s v (i+1))) (nodeIndex (nodeAt j++[l]))=true := by
    unfold againstII
    rw [ep']
    exact Bool.eq_true_of_not_eq_false hbit
  exact hmiss _ (List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
    l (ei.symm ▸ hlo) hle (hh.mp htrue)


def heapNumber (p : Word) : ℕ := p.foldl (fun n b=>2*n+b.toNat) 1

theorem heapNumber_append (p : Word) (b : Bool) :
    heapNumber (p++[b])=2*heapNumber p+b.toNat := by
  simp [heapNumber,List.foldl_append]

theorem heapNumber_pos (p : Word) : 0<heapNumber p := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p b ih =>
    rw [heapNumber_append]
    omega

theorem heapNumber_parent (p : Word) (b : Bool) : heapNumber p<heapNumber (p++[b]) := by
  rw [heapNumber_append]
  have h := heapNumber_pos p
  omega

theorem heapNumber_injective : Injective heapNumber := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro q h
    induction q using List.reverseRecOn with
    | nil => rfl
    | append_singleton q a _ =>
      have hp := heapNumber_pos q
      rw [heapNumber_append] at h
      change 1=2*heapNumber q+a.toNat at h
      omega
  | append_singleton p a ih =>
    intro q h
    induction q using List.reverseRecOn with
    | nil =>
      have hp := heapNumber_pos p
      rw [heapNumber_append] at h
      change 2*heapNumber p+a.toNat=1 at h
      omega
    | append_singleton q b _ =>
      rw [heapNumber_append,heapNumber_append] at h
      have e : a=b := by
        cases a <;> cases b <;> try rfl
        · change 2*heapNumber p+0=2*heapNumber q+1 at h
          omega
        · change 2*heapNumber p+1=2*heapNumber q+0 at h
          omega
      subst b
      have he : heapNumber p=heapNumber q := by omega
      exact congrArg (·++[a]) (ih he)

theorem earlierHeap_finite (p : Word) : {q : Word | heapNumber q<heapNumber p}.Finite :=
  (Set.finite_lt_nat (heapNumber p)).preimage heapNumber_injective.injOn

structure PausedAllocation (s : TreeII) (p : Word) where
  history : NatWord
  firstEnd : ℕ
  paused : PausedAt s history p.length

def pauseExtension {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (D : NatWord) (k : ℕ) : NatWord := (winning_tree_pause_reachable hs D k).choose

theorem pauseExtension_spec {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (D : NatWord) (k : ℕ) : PausedAt s (D++pauseExtension hs D k) k :=
  (winning_tree_pause_reachable hs D k).choose_spec

def previousReserveCapacity {s : TreeII} (p : Word)
    (f : ∀ q,heapNumber q<heapNumber p→PausedAllocation s q) : ℕ :=
  (earlierHeap_finite p).toFinset.sup (fun q=>
    if h : heapNumber q<heapNumber p then endAt s (f q h).history else 0)

theorem previousReserveCapacity_ge {s : TreeII} {p : Word}
    (f : ∀ q,heapNumber q<heapNumber p→PausedAllocation s q) {q : Word}
    (h : heapNumber q<heapNumber p) :
    endAt s (f q h).history≤previousReserveCapacity p f := by
  have hm : q∈(earlierHeap_finite p).toFinset := (Set.Finite.mem_toFinset _).mpr h
  have hv := Finset.le_sup
    (f:=fun r=>if h : heapNumber r<heapNumber p then endAt s (f r h).history else 0) hm
  simpa only [previousReserveCapacity,dite_eq_left h] using hv

def reserveStep {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s) (p : Word) :
    (∀ q,heapNumber q<heapNumber p→PausedAllocation s q)→PausedAllocation s p :=
  p.reverseRecOn
    (fun _=>
      let D := pauseExtension hs [] 0
      ⟨D,endAt s D,by
        change PausedAt s (pauseExtension hs [] 0) 0
        simpa only [List.nil_append] using pauseExtension_spec hs [] 0⟩)
    (fun q b _ f=>
      let H := (f q (heapNumber_parent q b)).history
      let d := previousReserveCapacity (q++[b]) f
      let J := H++[d]
      let D := J++pauseExtension hs J (q.length+1)
      ⟨D,endAt s J,by simpa only [List.length_append,List.length_singleton] using
        pauseExtension_spec hs J (q.length+1)⟩)

def reserveAllocate {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s) :
    (p : Word)→PausedAllocation s p :=
  (measure heapNumber).wf.fix (reserveStep hs)

theorem reserveAllocate_eq {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (p : Word) :
    reserveAllocate hs p=reserveStep hs p (fun q _=>reserveAllocate hs q) :=
  (measure heapNumber).wf.fix_eq (reserveStep hs) p

/-- The initial jump crosses all previously allocated endpoints. Any
subsequent new hit for a node in the parent's active list therefore
belongs to its own globally disjoint reserved interval. -/
theorem reserveAllocate_child {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (p : Word) (b : Bool) :
    ∃ d E,
      (reserveAllocate hs (p++[b])).history=(reserveAllocate hs p).history++[d]++E ∧
      (reserveAllocate hs (p++[b])).firstEnd=endAt s ((reserveAllocate hs p).history++[d]) ∧
      ∀ q,heapNumber q<heapNumber (p++[b])→
        endAt s (reserveAllocate hs q).history<(reserveAllocate hs (p++[b])).firstEnd := by
  nth_rw 1 [reserveAllocate_eq hs (p++[b])]
  simp only [reserveStep,List.reverseRecOn_concat]
  let d := previousReserveCapacity (p++[b]) (fun q _=>reserveAllocate hs q)
  let J := (reserveAllocate hs p).history++[d]
  refine ⟨d,pauseExtension hs J (p.length+1),rfl,?_ ,?_⟩
  · rw [reserveAllocate_eq hs (p++[b])]
    simp only [reserveStep,List.reverseRecOn_concat]
    rfl
  · intro q hq
    have h' := previousReserveCapacity_ge (fun q _=>reserveAllocate hs q) hq
    change endAt s (reserveAllocate hs q).history≤d at h'
    rw [reserveAllocate_eq hs (p++[b])]
    simp only [reserveStep,List.reverseRecOn_concat]
    change endAt s (reserveAllocate hs q).history<endAt s J
    exact h'.trans_lt (endAt_grows hs (reserveAllocate hs p).history d).2

theorem reserveAllocate_length {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (p : Word) :
    p.length≤(reserveAllocate hs p).history.length := by
  induction p using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton p b ih =>
    obtain ⟨d,E,e,_,_⟩ := reserveAllocate_child hs p b
    simp only [e,List.length_append,List.length_singleton]
    omega


def onBranchHist {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) : NatWord := (reserveAllocate hs (tapePrefix r n)).history

def onBranchStart {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) : ℕ := (reserveAllocate hs (tapePrefix r n)).firstEnd

theorem onBranch_child {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) :
    ∃ d E,onBranchHist hs r (n+1)=onBranchHist hs r n++[d]++E ∧
      onBranchStart hs r (n+1)=endAt s (onBranchHist hs r n++[d]) := by
  obtain ⟨d,E,e₁,e₂,_⟩ := reserveAllocate_child hs (tapePrefix r n) (r n)
  refine ⟨d,E,?_ ,?_⟩
  · unfold onBranchHist
    rw [prefix_succ]
    exact e₁
  · unfold onBranchStart onBranchHist
    rw [prefix_succ]
    exact e₂

theorem onBranch_extends {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n m : ℕ) (h : n≤m) : ∃ E,onBranchHist hs r m=onBranchHist hs r n++E := by
  induction m,h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ m hm ih =>
    obtain ⟨E,hE⟩ := ih
    obtain ⟨d,F,hF,_⟩ := onBranch_child hs r m
    exact ⟨E++[d]++F,by simp only [hF,hE,List.append_assoc]⟩

theorem onBranch_len {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) : n≤(onBranchHist hs r n).length := by
  simpa only [onBranchHist,prefix_length] using reserveAllocate_length hs (tapePrefix r n)

theorem onBranch_end_strict {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) : StrictMono (fun n=>endAt s (onBranchHist hs r n)) := by
  refine strictMono_nat_of_lt_succ (fun n=>?_ )
  obtain ⟨d,E,hE,_⟩ := onBranch_child hs r n
  exact (endAt_grows hs (onBranchHist hs r n) d).1.trans_le
    (hE.symm ▸ endAt_append hs (onBranchHist hs r n++[d]) E)

theorem onBranch_end_ge {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) : n≤endAt s (onBranchHist hs r n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (onBranch_end_strict hs r (Nat.lt_succ_self _)))

def branchDemand {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) : Baire := fun i=>
  (onBranchHist hs r (i+1))[i]'((Nat.lt_succ_self i).trans_le (onBranch_len hs r (i+1)))

theorem branchDemand_slot_prefix {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) :
    natPrefix (branchDemand hs r) (onBranchHist hs r n).length=onBranchHist hs r n := by
  refine List.ext_getElem (natPrefix_len _ _) ?_
  intro i _ hi
  let m := max n (i+1)
  obtain ⟨P,e⟩ := onBranch_extends hs r n m (le_max_left _ _)
  obtain ⟨R,f⟩ := onBranch_extends hs r (i+1) m (le_max_right _ _)
  have hi' := (Nat.lt_succ_self i).trans_le (onBranch_len hs r (i+1))
  have hbig : i<(onBranchHist hs r m).length := by
    rw [e,List.length_append]
    omega
  have e₁ : (onBranchHist hs r m)[i]=(onBranchHist hs r n)[i] := by
    simp only [e,List.getElem_append_left hi]
  have e₂ : (onBranchHist hs r m)[i]=(onBranchHist hs r (i+1))[i] := by
    simp only [f,List.getElem_append_left hi']
  simp only [natPrefix,List.getElem_ofFn,branchDemand]
  exact e₂.symm.trans e₁

theorem branchDemand_before_slot {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (n : ℕ) {D E : NatWord} (hp : onBranchHist hs r n=D++E) :
    natPrefix (branchDemand hs r) D.length=D := by
  have hm : D.length≤(onBranchHist hs r n).length := by rw [hp,List.length_append]; omega
  have eq := seqPrefix_take (branchDemand hs r) D.length (onBranchHist hs r n).length hm
  change (natPrefix (branchDemand hs r) (onBranchHist hs r n).length).take D.length=
    natPrefix (branchDemand hs r) D.length at eq
  rw [branchDemand_slot_prefix,hp,List.take_append_of_le_length le_rfl,List.take_length] at eq
  exact eq.symm

theorem branchDemand_agree {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    {r r' : Tape} {n : ℕ} (he : tapePrefix r n=tapePrefix r' n) :
    natPrefix (branchDemand hs r) n=natPrefix (branchDemand hs r') n := by
  apply (natPrefix_eq_iff _ _ _).mpr
  intro i hi
  have il : i+1≤n := Nat.succ_le_of_lt hi
  have er := seqPrefix_take r (i+1) n il
  have er' := seqPrefix_take r' (i+1) n il
  change (tapePrefix r n).take (i+1)=tapePrefix r (i+1) at er
  change (tapePrefix r' n).take (i+1)=tapePrefix r' (i+1) at er'
  have e : tapePrefix r (i+1)=tapePrefix r' (i+1) := er.symm.trans (he ▸ er')
  have he' := congrArg (fun p=>(reserveAllocate hs p).history[i]?) e
  have l := (Nat.lt_succ_self i).trans_le (onBranch_len hs r (i+1))
  have l' := (Nat.lt_succ_self i).trans_le (onBranch_len hs r' (i+1))
  change (onBranchHist hs r (i+1))[i]? = (onBranchHist hs r' (i+1))[i]? at he'
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem l',Option.some.injEq] at he'
  exact he'

theorem endAt_take_ge {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (v : Baire) (n : ℕ) : n≤endAt s (natPrefix v n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [natPrefix_append]
    exact Nat.succ_le_of_lt (ih.trans_lt (endAt_grows hs (natPrefix v n) (v n)).1)

def bankNodeSet {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s) (p : NatWord) :
    Set Tape := {r | reportBit (bitsAt s (natPrefix (branchDemand hs r) (nodeIndex p+1)))
      (nodeIndex p)=true}

theorem bankNodeSet_agree {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (p : NatWord) {r r' : Tape} (e : tapePrefix r (nodeIndex p+1)=tapePrefix r' (nodeIndex p+1)) :
    r∈bankNodeSet hs p ↔ r'∈bankNodeSet hs p := by
  simp only [bankNodeSet,mem_ofPred_eq,branchDemand_agree hs e]

theorem bankNodeSet_clopen {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (p : NatWord) : IsClopen (bankNodeSet hs p) := by
  have hom (r : Tape) : rawCylinder (tapePrefix r (nodeIndex p+1))∈𝓝 r :=
    (rawCylinder_open _).mem_nhds (by simp [rawCylinder])
  have same (r z : Tape) (h : z∈rawCylinder (tapePrefix r (nodeIndex p+1))) :
      r∈bankNodeSet hs p↔z∈bankNodeSet hs p := by
    have e : tapePrefix z (nodeIndex p+1)=tapePrefix r (nodeIndex p+1) := by
      simpa only [rawCylinder,mem_ofPred_eq,prefix_length] using h
    exact bankNodeSet_agree hs p e.symm
  refine ⟨isOpen_compl_iff.mp ?_,?_⟩
  · rw [isOpen_iff_mem_nhds]
    exact fun r hr=>mem_of_superset (hom r) (fun z hz h=>hr ((same r z hz).mpr h))
  · rw [isOpen_iff_mem_nhds]
    exact fun r hr=>mem_of_superset (hom r) (fun z hz=>(same r z hz).mp hr)

theorem bankNodeSet_success {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (P : SparseTreeSuccess G (againstII s (branchDemand hs r))) (p : NatWord) :
    r∈bankNodeSet hs p ↔ p∈P.tree := by
  have h : nodeIndex p < reportCut (P.partition.endpoint (nodeIndex p+1)) := by
    rw [P.endpoints]
    have bound := endAt_take_ge hs (branchDemand hs r) (nodeIndex p+1)
    exact (Nat.lt_succ_self _).trans_le (bound.trans (reportCut_ge _))
  exact P.reported (nodeIndex p+1) p h

theorem bankNodeSet_antitone {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (x : Baire) : Antitone (fun n=>bankNodeSet hs (natPrefix x n)) := by
  intro n m he r hr
  obtain ⟨P⟩ := hs.2 (branchDemand hs r)
  obtain ⟨v,hv⟩ := seqPrefix_append_right x he
  change natPrefix x m=natPrefix x n++v at hv
  have hm := (bankNodeSet_success hs r P _).mp hr
  rw [hv] at hm
  exact (bankNodeSet_success hs r P _).mpr (P.prefix_tree _ _ hm)

def bankTree {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s) : PrefixEventBank :=
  ⟨bankNodeSet hs,bankNodeSet_clopen hs,bankNodeSet_antitone hs⟩

theorem bankTree_body {G : Set NatWord→Prop} {s : TreeII} (hs : WinningTreeII G s)
    (r : Tape) (P : SparseTreeSuccess G (againstII s (branchDemand hs r))) :
    (bankTree hs).body r=PathBody P.tree := by
  ext x
  exact ⟨fun hx n=>(bankNodeSet_success hs r P _).mp (hx n),
    fun hx n=>(bankNodeSet_success hs r P _).mpr (hx n)⟩


theorem onBranch_first_crossing {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (r : Tape) (l k : ℕ) (hk : endAt s (onBranchHist hs r k)≤l) :
    ∃ n,k≤n ∧ endAt s (onBranchHist hs r n)≤l ∧ l<endAt s (onBranchHist hs r (n+1)) := by
  let hx : ∃ i : ℕ, l < endAt s (onBranchHist hs r (k+i+1)) :=
    ⟨l,(show l<k+l+1 by omega).trans_le (onBranch_end_ge hs r _)⟩
  let z := Nat.find hx
  refine ⟨k+z,by omega,?_ ,Nat.find_spec hx⟩
  by_cases h : z=0
  · simpa only [h,Nat.add_zero] using hk
  · have hz : z-1 < Nat.find hx := by change z-1<z; omega
    have hm := Nat.find_min hx hz
    rw [show (k+(z-1)+1)=k+z by omega] at hm
    exact le_of_not_gt hm

theorem onBranch_reserved_successor {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (r : Tape) (p : NatWord) (l k : ℕ)
    (hk : endAt s (onBranchHist hs r k)≤l) (hki : nodeIndex p≤k)
    (hm : r∈bankNodeSet hs (p++[l])) :
    ∃ n,k≤n ∧ onBranchStart hs r (n+1)≤l ∧ l<endAt s (onBranchHist hs r (n+1)) := by
  obtain ⟨n,hkn,low,high⟩ := onBranch_first_crossing hs r l k hk
  refine ⟨n,hkn,?_ ,high⟩
  obtain ⟨d,E,he,hfirst⟩ := onBranch_child hs r n
  let J := onBranchHist hs r n++[d]
  by_contra! hl
  rw [hfirst] at hl
  have paused : PausedAt s (onBranchHist hs r n) n := by
    simpa only [onBranchHist,prefix_length] using (reserveAllocate hs (tapePrefix r n)).paused
  have jn : nodeIndex p≤n := hki.trans hkn
  have hb := paused.2 d (nodeIndex p) jn l low hl
  rw [nodeAt_index] at hb
  obtain ⟨P⟩ := hs.2 (branchDemand hs r)
  have hp := (bankNodeSet_success hs r P (p++[l])).mp hm
  have hjp : natPrefix (branchDemand hs r) J.length=J := branchDemand_before_slot hs r (n+1) he
  have e : P.partition.endpoint J.length=endAt s J := by
    rw [P.endpoints]
    unfold againstII endAt
    rw [hjp]
  have jfirst : nodeIndex p<endAt s J :=
    jn.trans_lt (paused.1.trans (endAt_grows hs (onBranchHist hs r n) d).1)
  have hc : nodeIndex (p++[l])<reportCut (P.partition.endpoint J.length) := by
    rw [e]
    simpa only [nodeAt_index] using reportCut_covers_successor jfirst hl
  have htrue := (P.reported J.length (p++[l]) hc).mpr hp
  unfold againstII at htrue
  rw [hjp] at htrue
  change reportBit (bitsAt s J) (nodeIndex (p++[l]))=true at htrue
  exact Bool.false_ne_true (hb.symm.trans htrue)

theorem tapePrefix_cross_ne {r t : Tape} {i n m : ℕ} (hi : r i≠t i)
    (hin : i<n) (him : i<m) : tapePrefix r n≠tapePrefix t m := by
  intro h
  have eq := congrArg (fun p : Word=>p[i]?) h
  have v (u : Tape) (a : ℕ) (ha : i<a) : (tapePrefix u a)[i]?=some (u i) := by
    rw [List.getElem?_eq_getElem (show i<(tapePrefix u a).length from by rwa [prefix_length])]
    simp only [tapePrefix,List.getElem_ofFn]
  exact hi (by simpa only [v r n hin,v t m him,Option.some.injEq] using eq)

theorem branch_reserve_disjoint_of_earlier {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (r t : Tape) (n m : ℕ)
    (earlier : heapNumber (tapePrefix r (n+1))<heapNumber (tapePrefix t (m+1))) :
    endAt s (onBranchHist hs r (n+1))<onBranchStart hs t (m+1) := by
  obtain ⟨_,_,_,_,sep⟩ := reserveAllocate_child hs (tapePrefix t m) (t m)
  unfold onBranchStart onBranchHist
  rw [prefix_succ t m]
  apply sep
  rw [←prefix_succ]
  exact earlier

/-- At every fixed node, distinct physical branches have only bounded
common successors. The endpoint comparison is across all earlier
allocated nodes, not just across siblings at the same depth. -/
theorem bankTree_sibling_overlap_bounded {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) {r t : Tape} (distinct : r≠t) (p : NatWord) :
    ∃ L,∀ l≥L,¬(r∈bankNodeSet hs (p++[l]) ∧ t∈bankNodeSet hs (p++[l])) := by
  have disagree : ∃ i,r i≠t i := by
    by_contra! h
    exact distinct (funext h)
  obtain ⟨i,hi⟩ := disagree
  let k := max (i+1) (nodeIndex p)
  refine ⟨max (endAt s (onBranchHist hs r k)) (endAt s (onBranchHist hs t k)),?_⟩
  rintro l h ⟨hr,ht⟩
  obtain ⟨n,hn,hrlo,hrhi⟩ := onBranch_reserved_successor hs r p l k
    ((le_max_left _ _).trans h) (le_max_right _ _) hr
  obtain ⟨m,hm,htlo,hthi⟩ := onBranch_reserved_successor hs t p l k
    ((le_max_right _ _).trans h) (le_max_right _ _) ht
  have hne : tapePrefix r (n+1)≠tapePrefix t (m+1) := tapePrefix_cross_ne hi
    ((Nat.lt_succ_self i).trans_le ((le_max_left _ _).trans (hn.trans (Nat.le_succ _))))
    ((Nat.lt_succ_self i).trans_le ((le_max_left _ _).trans (hm.trans (Nat.le_succ _))))
  rcases lt_or_gt_of_ne (fun e=>hne (heapNumber_injective e)) with hlt|hgt
  · exact (not_lt_of_ge (htlo.trans hrhi.le)) (branch_reserve_disjoint_of_earlier hs r t n m hlt)
  · exact (not_lt_of_ge (hrlo.trans hthi.le)) (branch_reserve_disjoint_of_earlier hs t r m n hgt)

theorem bounded_siblings_finite_level (T : Set NatWord) (pref : PrefixTree T)
    (bd : ∀ p,∃ L,∀ l≥L,p++[l]∉T) (n : ℕ) :
    {p : NatWord | p.length=n ∧ p∈T}.Finite := by
  choose L hL using bd
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : NatWord)).subset
    intro p hp
    exact List.length_eq_zero_iff.mp hp.1
  | succ n ih =>
    let F (p : NatWord) := {l | l<L p}.image (fun l=>p++[l])
    have finite : (⋃ p∈{q : NatWord | q.length=n ∧ q∈T},F p).Finite :=
      ih.biUnion (fun p _=>(Set.finite_lt_nat (L p)).image (fun l=>p++[l]))
    apply finite.subset
    intro p hp
    have notNil : p≠[] := by
      intro h
      have e := hp.1
      rw [h,List.length_nil] at e
      omega
    let q := p.dropLast
    let l := p.getLast notNil
    have e : q++[l]=p := List.dropLast_append_getLast notNil
    have lenq : q.length=n := by
      have el := congrArg List.length e
      simp only [List.length_append,List.length_singleton,hp.1] at el
      omega
    have hmem : q++[l]∈T := e.symm ▸ hp.2
    have lc : l<L q := lt_of_not_ge (fun h=>hL q l h hmem)
    exact mem_iUnion₂.mpr ⟨q,⟨lenq,pref q [l] hmem⟩,show p∈F q from ⟨l,lc,e⟩⟩

theorem bankTree_common_level_bound {G : Set NatWord→Prop} {s : TreeII}
    (hs : WinningTreeII G s) (r t : Tape) (h : r≠t) (n : ℕ) :
    ∃ L : ℕ, ∀ p : NatWord, p.length = n+1 → r∈(bankTree hs).nodes p →
      t∈(bankTree hs).nodes p → p.getLastD 0≤L := by
  obtain ⟨P⟩ := hs.2 (branchDemand hs r)
  obtain ⟨Q⟩ := hs.2 (branchDemand hs t)
  let T : Set NatWord := {p | r∈bankNodeSet hs p ∧ t∈bankNodeSet hs p}
  have pref : PrefixTree T := by
    intro p v hv
    exact ⟨(bankNodeSet_success hs r P p).mpr (P.prefix_tree p v
      ((bankNodeSet_success hs r P _).mp hv.1)),
      (bankNodeSet_success hs t Q p).mpr (Q.prefix_tree p v
        ((bankNodeSet_success hs t Q _).mp hv.2))⟩
  have fin := bounded_siblings_finite_level T pref (bankTree_sibling_overlap_bounded hs h) (n+1)
  obtain ⟨L,hL⟩ := (fin.image (fun p=>p.getLastD 0)).bddAbove
  exact ⟨L,fun p hp hr ht=>hL ⟨p,⟨hp,hr,ht⟩,rfl⟩⟩

/-- Lemma 8.4.3 at the original scope. Its only local determinacy premise
really is the ordinary countable-move coherent tree-report game above. -/
theorem printed_bounding_on_full_classes_8_4_3 {Y : Type*} (q : Tape→QuotientCarrier Y)
    (_surj : Surjective q) (_count : ∀ y,(q ⁻¹' {y}).Countable)
    (τ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure τ] (none : NoRawHit q τ)
    {A : Set Tape} (g : A→Baire) (hg : Continuous g)
    (det : SparseTreeGameDetermined (fun T=>LargeRead q τ g (PathBody T))) :
    ∃ h : Baire,ClassSmall q τ (Subtype.val '' {t : A | ¬BaireEventuallyBelow (g t) h}) := by
  by_contra! h
  have large : LargeRead q τ g univ := by
    intro u
    simpa only [Escapes,mem_univ,true_and] using h u
  obtain ⟨s,hs⟩ := sparse_winning_tree_II (fun T=>LargeRead q τ g (PathBody T))
    (large_sparse_for_each_partition q τ none g hg large) det
  refine class_bounding_from_clopen_tree_bank q τ none g hg (bankTree hs) ?_
    (bankTree_common_level_bound hs)
  intro r
  obtain ⟨P⟩ := hs.2 (branchDemand hs r)
  rw [bankTree_body hs r P]
  exact P.good_tree

#print axioms bankTree_common_level_bound
#print axioms printed_bounding_on_full_classes_8_4_3

#print axioms bankTree_body

#print axioms reserveAllocate_child
#print axioms reserveAllocate_length

#print axioms winning_tree_pause_reachable

end
end InvariantsUniversality.Chapter8.ClassHitTests
