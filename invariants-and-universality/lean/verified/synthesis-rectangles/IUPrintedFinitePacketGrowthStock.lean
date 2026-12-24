import IUPrintedCorpusAllSplitChartsStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedPrefixRead_ne_after {x y : ℕ→ℕ}
    (f : ∀ n, (Fin (n+1)→ℕ)≃ℕ) {n m : ℕ} (hn : n≤m)
    (he : prefixRead n (f n) x≠prefixRead n (f n) y) :
    prefixRead m (f m) x≠prefixRead m (f m) y := by
  intro h
  apply he
  apply congrArg (f n)
  funext k
  have e := congrFun ((f m).injective h) ⟨k.1,k.2.trans_le (Nat.succ_le_succ hn)⟩
  exact e

structure PrintedOldPathBank {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) where
  index : Type v
  finite : Finite index
  rank : index→Rank a
  lim : ∀ i,IsSuccLimit (rank i).1
  source : index→ℕ→ℕ
  target : index→ℕ→ℕ
  separatedAt : ℕ
  srcSeparated : ∀ i j, i≠j→ rank i=rank j →
    prefixRead separatedAt (S.words (rank i) separatedAt) (source i) ≠
      prefixRead separatedAt (S.words (rank i) separatedAt) (source j)
  tgtSeparated : ∀ i j, i≠j→ rank i=rank j →
    prefixRead separatedAt (S.words (rank i) separatedAt) (target i) ≠
      prefixRead separatedAt (S.words (rank i) separatedAt) (target j)

namespace PrintedOldPathBank

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

def rung (B : PrintedOldPathBank.{u,v} S) (i : B.index) (n : ℕ) : Rank a :=
  (scheduleLadder L (B.rank i) (B.lim i) n).1

def src (B : PrintedOldPathBank.{u,v} S) (i : B.index) (n : ℕ) : ℕ :=
  prefixRead n (S.words (B.rank i) n) (B.source i)

def tgt (B : PrintedOldPathBank.{u,v} S) (i : B.index) (n : ℕ) : ℕ :=
  prefixRead n (S.words (B.rank i) n) (B.target i)

def forced (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (r : Rank a) (i j : ℕ) : Prop :=
  ∃ (h : B.index) (n : ℕ),lo≤n ∧ n≤top h ∧ B.rung h n=r ∧ B.src h n=i ∧ B.tgt h n=j

theorem forced_finite (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ) :
    {q : Rank a×ℕ×ℕ | B.forced lo top q.1 q.2.1 q.2.2}.Finite := by
  let _ := B.finite
  let f : (Σ i : B.index, Fin (top i+1))→Rank a×ℕ×ℕ := fun p=>(B.rung p.1 p.2.1,B.src p.1 p.2.1,B.tgt p.1 p.2.1)
  have hfin : (range f).Finite := finite_range f
  refine hfin.subset ?_
  rintro ⟨r,i,j⟩ ⟨h,n,_,hn,hr,hi,hj⟩
  exact ⟨⟨h,⟨n,Nat.lt_succ_of_le hn⟩⟩,Prod.ext hr (Prod.ext hi hj)⟩

theorem occurrence_same (B : PrintedOldPathBank.{u,v} S)
    {i j : B.index} {n m : ℕ} (e : B.rung i n=B.rung j m) :
    B.rank i=B.rank j ∧ n=m :=
  S.disjoint (B.rank i) (B.rank j) (B.lim i) (B.lim j) n m
    (congrArg (fun r : Rank a=>r.1) e)

theorem forced_leftUnique (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo) {r : Rank a} {i j k : ℕ}
    (h₁ : B.forced lo top r i j) (h₂ : B.forced lo top r i k) : j=k := by
  obtain ⟨a,n,hn,_,hR,hI,hJ⟩ := h₁
  obtain ⟨b,m,_,_,hR',hI',hK⟩ := h₂
  obtain ⟨hab,hm⟩ := B.occurrence_same (hR.trans hR'.symm)
  subst m
  have he : a=b := by
    by_contra e
    have H := printedPrefixRead_ne_after (S.words (B.rank a)) (hlo.trans hn) (B.srcSeparated a b e hab)
    have hQ := hI.trans hI'.symm
    change prefixRead n (S.words (B.rank a) n) (B.source a)=prefixRead n (S.words (B.rank b) n) (B.source b) at hQ
    rw [←hab] at hQ
    exact H hQ
  subst b
  exact hJ.symm.trans hK

theorem forced_rightUnique (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo) {r : Rank a} {i j k : ℕ}
    (h₁ : B.forced lo top r i k) (h₂ : B.forced lo top r j k) : i=j := by
  obtain ⟨a,n,hn,_,hR,hI,hJ⟩ := h₁
  obtain ⟨b,m,_,_,hR',hI',hK⟩ := h₂
  obtain ⟨hab,hm⟩ := B.occurrence_same (hR.trans hR'.symm)
  subst m
  have he : a=b := by
    by_contra e
    have H := printedPrefixRead_ne_after (S.words (B.rank a)) (hlo.trans hn) (B.tgtSeparated a b e hab)
    have hQ := hJ.trans hK.symm
    change prefixRead n (S.words (B.rank a) n) (B.target a)=prefixRead n (S.words (B.rank b) n) (B.target b) at hQ
    rw [←hab] at hQ
    exact H hQ
  subst b
  exact hI.symm.trans hI'

theorem parent_step (B : PrintedOldPathBank.{u,v} S)
    (i : B.index) (n : ℕ) (p : ParentSpec (B.rung i (n+1)))
    (hp : (scheduleNode S (B.rung i (n+1))).parent=some p) :
    p.rank.1=B.rung i n ∧
      p.parent (B.src i (n+1))=B.src i n ∧ p.parent (B.tgt i (n+1))=B.tgt i n := by
  obtain ⟨hlt,hN⟩ := scheduleNode_limitLater S (B.rank i) (B.lim i) n
  have he := hp
  unfold rung at he
  rw [hN] at he
  have eq := Option.some.inj he
  subst p
  refine ⟨rfl,?_,?_⟩ <;> simp only [src,tgt,prefixRead,Equiv.symm_apply_apply] <;> rfl

theorem forced_parentClosure (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (old : Rank a→ℕ→ℕ→Prop)
    (hOld' : ∀ i : B.index,∀ n,lo=n+1 → old (B.rung i n) (B.src i n) (B.tgt i n)) :
    ∀ r i j, B.forced lo top r i j → ∀ p : ParentSpec r,
      (scheduleNode S r).parent=some p →
      B.forced lo top p.rank.1 (p.parent i) (p.parent j) ∨ old p.rank.1 (p.parent i) (p.parent j) := by
  intro r i j h p hp
  obtain ⟨q,n,hn,ht,rfl,rfl,rfl⟩ := h
  cases n with
  | zero =>
    let o : Occurrence L (B.rung q 0) := ⟨B.rank q,B.lim q,0,rfl⟩
    have hEq : (scheduleNode S (B.rung q 0)).parent=none := by
      rw [scheduleNode_occurrence S o]
      rfl
    exact False.elim (by rw [hEq] at hp; cases hp)
  | succ n =>
    obtain ⟨hR,hI,hJ⟩ := B.parent_step q n p hp
    rw [hR,hI,hJ]
    by_cases he : lo≤n
    · exact Or.inl ⟨q,n,he,(Nat.le_succ _).trans ht,rfl,rfl,rfl⟩
    · have E : lo=n+1 := by omega
      exact Or.inr (hOld' q n E)

end PrintedOldPathBank

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.forced_leftUnique
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.forced_rightUnique
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedOldPathBank.forced_parentClosure

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedNodePhysicalParent {a : Ordinal.{u}} {r : Rank a} (N : NodeChart r) (i : ℕ) : ℕ :=
  N.physicalParentCode (N.parentSlot i)

theorem printedNodePhysicalParent_none {a : Ordinal.{u}} {r : Rank a} (N : NodeChart r)
    (h : N.parent=none) (i j : ℕ) :
    printedNodePhysicalParent N i=printedNodePhysicalParent N j := by
  cases N <;> simp_all [printedNodePhysicalParent,NodeChart.parent,NodeChart.parentSlot]

theorem printedNode_inj_parent_and_slot {a : Ordinal.{u}} {r : Rank a} (N : NodeChart r)
    (i j : ℕ) (hP : printedNodePhysicalParent N i=printedNodePhysicalParent N j)
    (hS : N.slot i=N.slot j) : i=j := by
  apply (N.pairPosition PairChildSpec.plain).injective
  apply Prod.ext
  · rw [NodeChart.pairPosition_parentSlot,NodeChart.pairPosition_parentSlot]
    exact N.physicalParentCode.injective hP
  · rw [NodeChart.pairPosition_slot,NodeChart.pairPosition_slot,hS]

structure PrintedFiniteSingleGraph {a : Ordinal.{u}} (S : PrintedSchedule L a) where
  graph : Rank a→ℕ→ℕ→Prop
  finite : ∀ r,{q : ℕ×ℕ | graph r q.1 q.2}.Finite
  leftUnique : ∀ r i j k, graph r i j→graph r i k→j=k
  rightUnique : ∀ r i j k, graph r i k→graph r j k→i=j
  ancestor : ∀ r i j, graph r i j→∀ p : ParentSpec r,
    (scheduleNode S r).parent=some p → graph p.rank.1 (p.parent i) (p.parent j)

namespace PrintedFiniteSingleGraph
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}

noncomputable def localMatching (G : PrintedFiniteSingleGraph S) (r : Rank a) (parent : ℕ) :
    FiniteIndexMatching := by
  let N := scheduleNode S r
  let F := ((G.finite r).toFinset.filter (fun q=>printedNodePhysicalParent N q.1=parent)).image
    (fun q=>(N.slot q.1,N.slot q.2))
  refine ⟨F,?_,?_⟩
  · intro a b c hb hc
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hb
    obtain ⟨v,hv,f⟩ := Finset.mem_image.mp hc
    have e₁ : N.slot u.1=N.slot v.1 := (Prod.mk.inj e).1.trans (Prod.mk.inj f).1.symm
    have hParent : printedNodePhysicalParent N u.1=printedNodePhysicalParent N v.1 :=
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have ep := printedNode_inj_parent_and_slot N u.1 v.1 hParent e₁
    have hu' : G.graph r u.1 u.2 := (G.finite r).mem_toFinset.mp (Finset.mem_filter.mp hu).1
    have hv' : G.graph r u.1 v.2 := ep.symm ▸ ((G.finite r).mem_toFinset.mp (Finset.mem_filter.mp hv).1)
    exact (Prod.mk.inj e).2.symm.trans
      ((congrArg N.slot (G.leftUnique r u.1 u.2 v.2 hu' hv')).trans (Prod.mk.inj f).2)
  · intro a b c hb hc
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hb
    obtain ⟨v,hv,f⟩ := Finset.mem_image.mp hc
    have e₂ : N.slot u.2=N.slot v.2 := (Prod.mk.inj e).2.trans (Prod.mk.inj f).2.symm
    have hParent : printedNodePhysicalParent N u.1=printedNodePhysicalParent N v.1 :=
      (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have hu' : G.graph r u.1 u.2 := (G.finite r).mem_toFinset.mp (Finset.mem_filter.mp hu).1
    have hv' : G.graph r v.1 v.2 := (G.finite r).mem_toFinset.mp (Finset.mem_filter.mp hv).1
    have hTarget : printedNodePhysicalParent N u.2=printedNodePhysicalParent N v.2 := by
      cases hN : N.parent with
      | none => exact printedNodePhysicalParent_none N hN u.2 v.2
      | some p =>
        apply Eq.trans (N.parentSlot_isParent hN u.2)
        apply Eq.trans _ (N.parentSlot_isParent hN v.2).symm
        have eq : p.parent u.1=p.parent v.1 :=
          (N.parentSlot_isParent hN u.1).symm.trans (hParent.trans (N.parentSlot_isParent hN v.1))
        have uu := G.ancestor r u.1 u.2 hu' p hN
        have vv := G.ancestor r v.1 v.2 hv' p hN
        rw [←eq] at vv
        exact G.leftUnique p.rank.1 _ _ _ uu vv
    have ev := printedNode_inj_parent_and_slot N u.2 v.2 hTarget e₂
    have hv' : G.graph r v.1 u.2 := ev.symm ▸ hv'
    exact (Prod.mk.inj e).1.symm.trans
      ((congrArg N.slot (G.rightUnique r u.1 v.1 u.2 hu' hv')).trans (Prod.mk.inj f).1)

theorem localMatching_contains (G : PrintedFiniteSingleGraph S) (r : Rank a) {i j : ℕ}
    (h : G.graph r i j) :
    ((scheduleNode S r).slot i,(scheduleNode S r).slot j)∈
      (G.localMatching r (printedNodePhysicalParent (scheduleNode S r) i)).graph := by
  unfold localMatching
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨(G.finite r).mem_toFinset.mpr h,rfl⟩,rfl⟩

def complete (G : PrintedFiniteSingleGraph S) : RawReindexing (printedDiagramSpec S) :=
  parentwisePrintedReindex S (fun r p => (G.localMatching r p).perm)

theorem complete_matches (G : PrintedFiniteSingleGraph S) (r : Rank a) (i j : ℕ)
    (h : G.graph r i j) : G.complete.perm r i=j := by
  have wf : WellFounded (fun r q : Rank a=>r.1<q.1) := InvImage.wf Subtype.val (wellFounded_lt (α:=Ordinal.{u}))
  induction r using wf.induction generalizing i j with
  | h r ih =>
    let N := scheduleNode S r
    let F := G.complete
    apply printedNode_inj_parent_and_slot N ((F.perm r) i) j
    · cases hN : N.parent with
      | none => exact printedNodePhysicalParent_none N hN _ _
      | some p =>
        have hShape : parentSpec ((printedDiagramSpec S).shape r)=some p := by
          rw [(printedDiagramAddressData S).nodeParent]
          exact hN
        unfold printedNodePhysicalParent
        rw [N.parentSlot_isParent hN,N.parentSlot_isParent hN,F.parent r p hShape,
          ih p.rank.1 p.rank.2 (p.parent i) (p.parent j) (G.ancestor r i j h p hN)]
    · have hp := parentwisePrintedReindex_child S (fun r p=>(G.localMatching r p).perm) r i
      exact hp.trans ((G.localMatching r _).perm_matches (G.localMatching_contains r h))

end PrintedFiniteSingleGraph
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.complete_matches

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

universe z

def PrintedFiniteSingleGraph.extendForced {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (G : PrintedFiniteSingleGraph S)
    (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo)
    (hSep : ∀ i : B.index,∀ n, lo≤n→n≤top i→∀ j k,¬G.graph (B.rung i n) j k)
    (hOld : ∀ i : B.index,∀ n,lo=n+1→G.graph (B.rung i n) (B.src i n) (B.tgt i n)) :
    PrintedFiniteSingleGraph S where
  graph r i j := G.graph r i j ∨ B.forced lo top r i j
  finite := by
    intro r
    let f (q : ℕ×ℕ) := (r,q.1,q.2)
    have hF := (B.forced_finite lo top).preimage (f:=f)
      (fun q _ q' _ e=> (Prod.mk.inj e).2)
    exact (G.finite r).union hF
  leftUnique := by
    intro r i j k hi hk
    rcases hi with hi | hi <;> rcases hk with hk | hk
    · exact G.leftUnique _ _ _ _ hi hk
    · obtain ⟨q,n,h₀,h₁,rfl,_,_⟩ := hk
      exact False.elim (hSep q n h₀ h₁ _ _ hi)
    · obtain ⟨q,n,h₀,h₁,rfl,_,_⟩ := hi
      exact False.elim (hSep q n h₀ h₁ _ _ hk)
    · exact B.forced_leftUnique lo top hlo hi hk
  rightUnique := by
    intro r i j k hi hk
    rcases hi with hi | hi <;> rcases hk with hk | hk
    · exact G.rightUnique _ _ _ _ hi hk
    · obtain ⟨q,n,h₀,h₁,rfl,_,_⟩ := hk
      exact False.elim (hSep q n h₀ h₁ _ _ hi)
    · obtain ⟨q,n,h₀,h₁,rfl,_,_⟩ := hi
      exact False.elim (hSep q n h₀ h₁ _ _ hk)
    · exact B.forced_rightUnique lo top hlo hi hk
  ancestor := by
    intro r i j h p hp
    rcases h with h|h
    · exact Or.inl (G.ancestor _ _ _ h _ hp)
    · exact (B.forced_parentClosure lo top G.graph hOld _ _ _ h _ hp).symm

theorem PrintedFiniteSingleGraph.extendForced_rung {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} (G : PrintedFiniteSingleGraph S)
    (B : PrintedOldPathBank.{u,v} S) (lo : ℕ) (top : B.index→ℕ)
    (hlo : B.separatedAt≤lo)
    (hSep : ∀ i : B.index,∀ n, lo≤n→n≤top i→∀ j k,¬G.graph (B.rung i n) j k)
    (hOld : ∀ i : B.index,∀ n,lo=n+1→G.graph (B.rung i n) (B.src i n) (B.tgt i n))
    (i : B.index) (n : ℕ) (hn0 : lo≤n) (hn1 : n≤top i) :
    (G.extendForced B lo top hlo hSep hOld).complete.perm (B.rung i n) (B.src i n)=B.tgt i n :=
  PrintedFiniteSingleGraph.complete_matches _ _ _ _ (Or.inr ⟨i,n,hn0,hn1,rfl,rfl,rfl⟩)

def FiniteIndexMatching.empty : FiniteIndexMatching :=
  ⟨∅,fun _ _ _ h _=>False.elim (Finset.notMem_empty _ h),fun _ _ _ h _=>False.elim (Finset.notMem_empty _ h)⟩

def FiniteIndexMatching.insertFresh (M : FiniteIndexMatching) (i j : ℕ)
    (hi : i∉M.domain) (hj : j∉M.range) : FiniteIndexMatching where
  graph := insert (i,j) M.graph
  forward_unique := by
    intro e f g h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h₁|h₁ <;> rcases Finset.mem_insert.mp h₂ with h₂|h₂
    · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
    · have em := Finset.mem_image_of_mem Prod.fst h₂
      exact False.elim (hi ((Prod.mk.inj h₁).1 ▸ em))
    · have em := Finset.mem_image_of_mem Prod.fst h₁
      exact False.elim (hi ((Prod.mk.inj h₂).1 ▸ em))
    · exact M.forward_unique _ _ _ h₁ h₂
  backward_unique := by
    intro e f g h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h₁|h₁ <;> rcases Finset.mem_insert.mp h₂ with h₂|h₂
    · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
    · have em := Finset.mem_image_of_mem Prod.snd h₂
      exact False.elim (hj ((Prod.mk.inj h₁).2 ▸ em))
    · have em := Finset.mem_image_of_mem Prod.snd h₁
      exact False.elim (hj ((Prod.mk.inj h₂).2 ▸ em))
    · exact M.backward_unique _ _ _ h₁ h₂

inductive PrintedLocalMatchCell (a : Ordinal.{u})
  | prefixCell (r : Rank a) (p : ℕ)
  | shared (p : ℕ)
  | privateCell (s : Bool) (p : ℕ)
  | firstClass (p : ℕ) (kind : SplitClassKind)
  | firstMember (s : Bool) (p : ℕ) (kind : SplitClassKind) (k : ℕ)
  | extraClass (s : Bool) (p : ℕ)
  | extraMember (s : Bool) (p k : ℕ)
  | ordinary (s : Bool) (r : Rank a) (p : ℕ)
  deriving DecidableEq

def TypedPairFinitePackets.cell {a : Ordinal.{u}} (P : TypedPairFinitePackets a) :
    PrintedLocalMatchCell a→FiniteIndexMatching
  | .prefixCell r p => P.commonPrefix r p
  | .shared p => P.commonSplit p
  | .privateCell s p => P.privateSplit s p
  | .firstClass p k => P.firstClasses p k
  | .firstMember s p k i => P.firstMembers s p k i
  | .extraClass s p => P.extraClasses s p
  | .extraMember s p i => P.extraMembers s p i
  | .ordinary s r p => P.ordinary s r p

def TypedPairFinitePackets.ofCells {a : Ordinal.{u}} (F : PrintedLocalMatchCell a→FiniteIndexMatching) :
    TypedPairFinitePackets a :=
  ⟨fun r p=>F (.prefixCell r p),fun p=>F (.shared p),fun s p=>F (.privateCell s p),
    fun p k=>F (.firstClass p k),fun s p k i=>F (.firstMember s p k i),
    fun s p=>F (.extraClass s p),fun s p i=>F (.extraMember s p i),fun s r p=>F (.ordinary s r p)⟩

theorem TypedPairFinitePackets.ofCells_read {a : Ordinal.{u}}
    (F : PrintedLocalMatchCell a→FiniteIndexMatching) (c : PrintedLocalMatchCell a) :
    (TypedPairFinitePackets.ofCells F).cell c=F c := by cases c <;> rfl

def TypedPairFinitePackets.insertFresh {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (hi : i∉(B.cell c).domain) (hj : j∉(B.cell c).range) :
    TypedPairFinitePackets a :=
  TypedPairFinitePackets.ofCells (Function.update B.cell c ((B.cell c).insertFresh i j hi hj))

theorem TypedPairFinitePackets.insertFresh_contains {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (hi : i∉(B.cell c).domain) (hj : j∉(B.cell c).range) :
    (i,j)∈((B.insertFresh c i j hi hj).cell c).graph := by
  simp [TypedPairFinitePackets.insertFresh,TypedPairFinitePackets.ofCells_read,FiniteIndexMatching.insertFresh]

theorem TypedPairFinitePackets.insertFresh_monotone {a : Ordinal.{u}} (B : TypedPairFinitePackets a)
    (c : PrintedLocalMatchCell a) (i j : ℕ) (hi : i∉(B.cell c).domain) (hj : j∉(B.cell c).range)
    (d : PrintedLocalMatchCell a) :
    (B.cell d).graph⊆((B.insertFresh c i j hi hj).cell d).graph := by
  unfold TypedPairFinitePackets.insertFresh
  rw [TypedPairFinitePackets.ofCells_read]
  by_cases he : d=c
  · subst d
    rw [Function.update_self]
    exact Finset.subset_insert _ _
  · rw [Function.update_of_ne he]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedFiniteSingleGraph.extendForced_rung
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.insertFresh_monotone
