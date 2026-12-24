import IUPrintedIndependentOrdinaryBaseFused

universe u v

namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem FinitePairGraph.graph_pick (G : FinitePairGraph S k)
    (s : Bool) (t : Rank a×ℕ) (h : G.Covers s t) :
    (G.side s).graph t.1 (G.pick s t.1 t.2) t.2 := by
  obtain ⟨i,hi⟩ := h
  rwa [G.pick_eq_of_graph s _ _ _ hi]

theorem FinitePairGraph.covers_active (G : FinitePairGraph S k)
    (r : Rank a) (b s : Bool) (h : activeAt k r b s) (j : ℕ) :
    G.Covers s (r,j) ↔ G.Covers b (r,j) := by
  rcases h with rfl|h
  · rfl
  · exact (G.covers_shared s (r,j) h).trans (G.covers_shared b (r,j) h).symm

theorem FinitePairGraph.pick_active (G : FinitePairGraph S k)
    (r : Rank a) (b s : Bool) (h : activeAt k r b s) (j : ℕ) :
    G.pick s r j=G.pick b r j := by
  rcases h with rfl|h
  · rfl
  · unfold pick
    cases s <;> cases b <;> simp [G.complete_agreesBelow r h]

def FinitePairGraph.pullbackTarget (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1) :
    IndependentPairData (printedDiagramSpec S) k.1 :=
  pairOfDiagrams k.1 ((G.side false).complete.inverse.map d.left)
    ((G.side true).complete.inverse.map d.right)

theorem FinitePairGraph.pullbackTarget_read (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1) (s : Bool) :
    allRead S k (G.pullbackTarget d) s=(G.side s).complete.inverse.map (allRead S k d s) := by
  cases s
  · exact pairOfDiagrams_left k.1 _ _
  · exact pairOfDiagrams_right k.1 _ _ (mapped_raw_prefix_same d _ _ (fun r hr=>
      congrArg Equiv.symm (G.complete_agreesBelow r hr)))

theorem FinitePairGraph.pullbackTarget_score (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1) (s : Bool)
    (q : PrintedRawFiniteRead L S) (h : q.targetHolds (readSide d s)) :
    (q.reassignSource (G.pick s)).sourceHolds (readSide (G.pullbackTarget d) s) := by
  let F := (G.side s).complete
  have hm : (q.reassignSource (G.pick s)).respectsMatch (fun r i j=>F.perm r i=j) := by
    apply (q.reassignSource_respectsMatch _ _).mpr
    exact fun t _=>(F.perm t.1).apply_symm_apply t.2
  apply ((q.reassignSource (G.pick s)).target_after_iff _ F hm).mp
  apply (q.reassignSource_targetHolds _ _).mpr
  change q.targetHolds (F.map (allRead S k (G.pullbackTarget d) s))
  rw [G.pullbackTarget_read,F.inverseMap]
  exact h

theorem raw_side_agree (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s t : Bool) (r : Rank a) (h : r.1<k.1) :
    allRead S k p s r=allRead S k p t r := by
  cases s <;> cases t
  · rfl
  · exact p.prefix_same r h
  · exact (p.prefix_same r h).symm
  · rfl

theorem raw_bit_side_eq (z : IndependentPairData (printedDiagramSpec S) k.1)
    (q r : Rank a) (h : q.1+1=r.1) (s t : Bool) (i j : ℕ)
    (hEq : s=t ∨ r.1<k.1) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.bit s q r h i j)=
      occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.bit t q r h i j) := by
  rcases hEq with rfl|hlt
  · rfl
  · obtain ⟨p,hq,e⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    rw [occurrenceReadRaw_bit _ _ _ _ _ _ _ _ _ _ p e,
      occurrenceReadRaw_bit _ _ _ _ _ _ _ _ _ _ p e,raw_side_agree z s t r hlt]

theorem raw_base_active (z : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (hr : r.1=0) (b s : Bool) (i : ℕ)
    (h : activeAt k r b s) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.base s r hr i)=
      occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.base b r hr i) := by
  rcases h with rfl|h
  · rfl
  · have e := shape_at_base ((printedDiagramSpec S).shape r) hr
    rw [occurrenceReadRaw_base _ _ _ _ _ _ _ _ e,occurrenceReadRaw_base _ _ _ _ _ _ _ _ e,
      raw_side_agree z s b r h]

theorem raw_path_active (z : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (hr : IsSuccLimit r.1) (b s : Bool) (i : ℕ)
    (h : activeAt k r b s) :
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.path s r hr i)=
      occurrenceReadRaw printedRawReaderSpec S k (allRead S k z) (.path b r hr i) := by
  rcases h with rfl|h
  · rfl
  · have e := scheduleShape_limit S r hr
    rw [occurrenceReadRaw_path _ _ _ _ _ _ _ _ _ _ e,occurrenceReadRaw_path _ _ _ _ _ _ _ _ _ _ e,
      raw_side_agree z s b r h]

theorem activeAt_slot_eq (r : Rank a) (b s : Bool) (j : ℕ)
    (h : activeAt k r b s) : slotFor k s (r,j)=slotFor k b (r,j) := by
  rcases h with rfl|h
  · rfl
  · simp [slotFor,h]

def FinitePairGraph.sourceSet (G : FinitePairGraph S k) (s : Bool) (r : Rank a) :
    Finset ℕ := ((G.side s).finite r).toFinset.image Prod.fst

theorem FinitePairGraph.mem_sourceSet (G : FinitePairGraph S k) (s : Bool) (r : Rank a)
    (i j : ℕ) (h : (G.side s).graph r i j) : i∈G.sourceSet s r :=
  Finset.mem_image.mpr ⟨(i,j),Set.Finite.mem_toFinset _ |>.mpr h,rfl⟩

def FinitePairGraph.avoidSources (G : FinitePairGraph S k) (r : Rank a) : Finset ℕ :=
  G.sourceSet false r ∪ G.sourceSet true r

theorem FinitePairGraph.fresh_of_avoids (G : FinitePairGraph S k) (s : Bool)
    (r : Rank a) (i : ℕ) (h : i∉G.avoidSources r) (j : ℕ) : ¬ (G.side s).graph r i j := by
  intro he
  have H := G.mem_sourceSet s r i j he
  cases s
  · exact h (Finset.mem_union_left _ H)
  · exact h (Finset.mem_union_right _ H)

#print axioms FinitePairGraph.pullbackTarget_score
#print axioms raw_bit_side_eq

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

abbrev LowerRank (r : Rank a) := {q : Rank a // q.1+1=r.1}
abbrev UpperRank (r : Rank a) := {q : Rank a // r.1+1=q.1}

instance lowerRank_finite (r : Rank a) : Finite (LowerRank r) := by
  let _ : Subsingleton (LowerRank r) := ⟨fun q t => Subtype.ext (Subtype.ext
    (printedOrdinalSucc_injective (q.2.trans t.2.symm)))⟩
  infer_instance

instance upperRank_finite (r : Rank a) : Finite (UpperRank r) := by
  let _ : Subsingleton (UpperRank r) := ⟨fun q t => Subtype.ext (Subtype.ext (q.2.symm.trans t.2))⟩
  infer_instance

def FinitePairGraph.enumeratePorts (G : FinitePairGraph S k)
    (r : Rank a) (b : Bool) {Q : Type v} [Finite Q] (rank : Q→Rank a) :
    List (Q×Bool×ℕ) :=
  letI : Fintype Q := Fintype.ofFinite Q
  let I : Finset (Q×Bool) := Finset.univ.filter (fun q=>activeAt k r b q.2)
  (I.biUnion (fun qs=>(G.sourceSet qs.2 (rank qs.1)).image (fun j=>(qs.1,qs.2,j)))).toList

theorem FinitePairGraph.mem_enumeratePorts (G : FinitePairGraph S k)
    (r : Rank a) (b : Bool) {Q : Type v} [Finite Q] (rank : Q→Rank a)
    (q : Q) (s : Bool) (i : ℕ) :
    (q,s,i)∈G.enumeratePorts r b rank ↔ activeAt k r b s ∧ i∈G.sourceSet s (rank q) := by
  unfold enumeratePorts
  simp only [Finset.mem_toList, Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mem_image,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨x,t,hA,j,hJ,rfl,rfl,rfl⟩
    exact ⟨hA,hJ⟩
  · rintro ⟨hA,hJ⟩
    exact ⟨q,s,hA,i,hJ,rfl,rfl,rfl⟩

theorem slotFor_key_eq {s t : Bool} {q r : Rank a} {i j : ℕ}
    (h : slotFor k s (q,i)=slotFor k t (r,j)) :
    q=r ∧ i=j ∧ (s=t ∨ r.1<k.1) := by
  have e := Prod.mk.inj (congrArg Prod.snd h)
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨rfl,rfl,?_⟩
  by_cases he : q.1<k.1
  · exact Or.inr he
  · left
    simpa [slotFor,he] using congrArg Prod.fst h

def FinitePairGraph.lowerPort (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) (v : LowerRank r×Bool×ℕ) : LowerPort r :=
  (v.1,v.2.1,v.2.2,occurrenceReadRaw printedRawReaderSpec S k (allRead S k d)
    (.bit v.2.1 v.1.1 r v.1.2 (G.pick b r j) v.2.2))

def FinitePairGraph.upperPort (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) (v : UpperRank r×Bool×ℕ) : UpperPort r :=
  (v.1,v.2.1,v.2.2,occurrenceReadRaw printedRawReaderSpec S k (allRead S k d)
    (.bit v.2.1 r v.1.1 v.1.2 v.2.2 (G.pick b r j)))

def FinitePairGraph.lowerPorts (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) : List (LowerPort r) :=
  (G.enumeratePorts r b (fun q : LowerRank r=>q.1)).map (G.lowerPort d r b j)

def FinitePairGraph.upperPorts (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) : List (UpperPort r) :=
  (G.enumeratePorts r b (fun q : UpperRank r=>q.1)).map (G.upperPort d r b j)

theorem FinitePairGraph.lowerPort_active (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) (x : LowerPort r)
    (hx : x∈G.lowerPorts d r b j) : activeAt k r b x.2.1 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact ((G.mem_enumeratePorts r b _ v.1 v.2.1 v.2.2).mp hv).1

theorem FinitePairGraph.upperPort_active (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ) (x : UpperPort r)
    (hx : x∈G.upperPorts d r b j) : activeAt k r b x.2.1 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact ((G.mem_enumeratePorts r b _ v.1 v.2.1 v.2.2).mp hv).1

theorem FinitePairGraph.lowerPorts_consistent (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ)
    (x : LowerPort r) (hx : x∈G.lowerPorts d r b j)
    (y : LowerPort r) (hy : y∈G.lowerPorts d r b j)
    (h : x.key k=y.key k) : x.2.2.2=y.2.2.2 := by
  obtain ⟨⟨q,s,i⟩,hX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨q',s',i'⟩,hY,rfl⟩ := List.mem_map.mp hy
  obtain ⟨eq,rfl,_⟩ := slotFor_key_eq h
  have hQ : q=q' := Subtype.ext eq
  subst q'
  refine raw_bit_side_eq d q.1 r q.2 s s' (G.pick b r j) i ?_
  rcases ((G.mem_enumeratePorts r b _ q s i).mp hX).1 with rfl|hS
  · rcases ((G.mem_enumeratePorts r s _ q s' i).mp hY).1 with rfl|hT
    · exact Or.inl rfl
    · exact Or.inr hT
  · exact Or.inr hS

theorem FinitePairGraph.upperPorts_consistent (G : FinitePairGraph S k)
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (j : ℕ)
    (x : UpperPort r) (hx : x∈G.upperPorts d r b j)
    (y : UpperPort r) (hy : y∈G.upperPorts d r b j)
    (h : x.key k=y.key k) : x.2.2.2=y.2.2.2 := by
  obtain ⟨⟨q,s,i⟩,_hX,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨q',s',i'⟩,_hY,rfl⟩ := List.mem_map.mp hy
  obtain ⟨eq,rfl,hR⟩ := slotFor_key_eq h
  have hQ : q=q' := Subtype.ext eq
  subst q'
  exact raw_bit_side_eq d r q.1 q.2 s s' i (G.pick b r j) hR

#print axioms FinitePairGraph.lowerPorts_consistent
#print axioms FinitePairGraph.upperPorts_consistent

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def readDepth : PrintedRawFiniteRead L S→ℕ
  | .base _ _ _ _ n _ => n
  | .bit .. => 0
  | .path _ _ _ _ n _ _ => n

def readBound (W : Bool→List (PrintedRawFiniteRead L S)) : ℕ :=
  ((W false++W true).map readDepth).toFinset.sup id+1

theorem readDepth_lt (W : Bool→List (PrintedRawFiniteRead L S))
    (s : Bool) (q : PrintedRawFiniteRead L S) (h : q∈W s) :
    readDepth q<readBound W := by
  have h' : q∈W false++W true := by
    cases s
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ h
  have hM : readDepth q∈((W false++W true).map readDepth).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem h')
  exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hM)

def requestedPayload (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (i N : ℕ) : List (ℕ×Bool) :=
  if h : r.1=0 then (List.range N).map (fun n=>(n,
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.base b r h i) n))
  else []

def requestedPrefix (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (i N : ℕ) : List ℕ :=
  if h : IsSuccLimit r.1 then List.ofFn (fun n : Fin N=>
    occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.path b r h i) n.1)
  else []

theorem requestedPayload_consistent
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (b : Bool) (i N : ℕ) (q : ℕ×Bool) (hq : q∈requestedPayload d r b i N)
    (t : ℕ×Bool) (ht : t∈requestedPayload d r b i N)
    (he : q.1=t.1) : q.2=t.2 := by
  unfold requestedPayload at hq ht
  split at hq
  · rename_i h
    rw [dite_eq_left h] at ht
    obtain ⟨n,_hn,rfl⟩ := List.mem_map.mp hq
    obtain ⟨m,_hm,rfl⟩ := List.mem_map.mp ht
    exact congrArg (occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.base b r h i)) he
  · exact False.elim (List.not_mem_nil hq)

theorem requestedPayload_mem
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (h : r.1=0) (b : Bool) (i N n : ℕ) (hn : n<N) :
    (n,occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.base b r h i) n)∈
      requestedPayload d r b i N := by
  rw [requestedPayload,dite_eq_left h]
  exact List.mem_map_of_mem (List.mem_range.mpr hn)

theorem requestedPrefix_length
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (h : IsSuccLimit r.1) (b : Bool) (i N : ℕ) :
    (requestedPrefix d r b i N).length=N := by
  rw [requestedPrefix,dite_eq_left h,List.length_ofFn]

theorem requestedPrefix_getElem
    (d : IndependentPairData (printedDiagramSpec S) k.1)
    (r : Rank a) (h : IsSuccLimit r.1) (b : Bool) (i N n : ℕ)
    (hn : n<(requestedPrefix d r b i N).length) :
    (requestedPrefix d r b i N)[n]'hn=
      occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.path b r h i) n := by
  simp [requestedPrefix,h]

theorem FinitePairGraph.insertFresh_pick_new
    (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (s : Bool) (hs : activeAt k r b s) :
    (G.insertFresh r b i j hI hJ hP).pick s r j=i :=
  (G.insertFresh r b i j hI hJ hP).pick_eq_of_graph s r i j
    (Or.inr ⟨hs,rfl,rfl,rfl⟩)

theorem FinitePairGraph.cover_before_other
    (G : FinitePairGraph S k) (r : Rank a) (b : Bool) (i j : ℕ) (hI hJ hP)
    (s : Bool) (t : Rank a×ℕ) (hn : t.1≠r)
    (h : (G.insertFresh r b i j hI hJ hP).Covers s t) : G.Covers s t :=
  ((G.insertFresh_covers_iff r b i j hI hJ hP s t).mp h).resolve_right
    (fun H=>hn (congrArg Prod.fst H.2))

theorem FinitePairGraph.parent_available (G : FinitePairGraph S k)
    (r : Rank a) (b : Bool) (j : ℕ) (h : G.ParentReady (b,r,j)) :
    ∃ n : ℕ, ∀ (s : Bool), activeAt k r b s →
       ∀ par : ParentSpec r,(scheduleNode S r).parent=some par →
         (G.side s).graph par.rank.1 n (par.parent j) := by
  cases he : (scheduleNode S r).parent with
  | none => exact ⟨0,fun _ _ _ e=>by cases e⟩
  | some par =>
    have hCov : G.Covers (slotFor k b (par.rank.1,par.parent j)).1
        (slotFor k b (par.rank.1,par.parent j)).2 :=
      h _ (by simp [requestedParent,he])
    have hB := (G.covers_slotFor b (par.rank.1,par.parent j)).mp hCov
    let i := G.pick b par.rank.1 (par.parent j)
    refine ⟨i,fun s hs p hp=>?_⟩
    have e := Option.some.inj hp
    subst p
    have hs' : activeAt k par.rank.1 b s := hs.imp_right (fun e=>par.rank.2.trans e)
    have hf := G.pick_active par.rank.1 b s hs' (par.parent j)
    rw [show i=G.pick s par.rank.1 (par.parent j) from hf.symm]
    exact G.graph_pick s _ ((G.covers_active _ _ _ hs' _).mpr hB)

#print axioms requestedPrefix_getElem
#print axioms FinitePairGraph.parent_available

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

/-- Compile the scored finite requested placement to one literal
ordinary source trial. Bits with both ends in the prefix are read once
physically; outgoing bits at the boundary retain each actual side. -/
theorem FinitePairGraph.extendOneOrdinary
    (G : FinitePairGraph S k)
    (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (hTrial : OrdinaryTrials S k p)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hTruth : ∀ s q,q∈W s → q.targetHolds (readSide d s))
    (hScore : G.Scored p W) (hPath : G.PathReady W)
    (r : Rank a) (b : Bool) (j : ℕ) (hCanonical : r.1<k.1→b=false)
    (hUnused : ¬G.Covers b (r,j)) (hParent : G.ParentReady (b,r,j))
    (hBelow : ∀ s q,q∈W s → ∀ t∈q.targetSlots,t.1.1<r.1→G.Covers s t) :
    ∃ B : FinitePairGraph S k,
      B.Includes G ∧ B.Scored p W ∧ B.PathReady W ∧ B.Covers b (r,j) := by
  let z := G.pullbackTarget d
  let N := readBound W
  let old := G.pick b r j
  obtain ⟨u,hu⟩ := G.parent_available r b j hParent
  obtain ⟨i,hi,hiPar,lo,up,pay,pa⟩ := hTrial r b hCanonical u
    (G.avoidSources r) (G.lowerPorts z r b j) (G.upperPorts z r b j)
    (requestedPayload z r b old N) (requestedPrefix z r b old N)
    (G.lowerPort_active z r b j) (G.upperPort_active z r b j)
    (G.lowerPorts_consistent z r b j) (G.upperPorts_consistent z r b j)
    (requestedPayload_consistent z r b old N)
  let hI (s : Bool) (_ : activeAt k r b s) (m : ℕ) := G.fresh_of_avoids s r i hi m
  let hJ (s : Bool) (hs : activeAt k r b s) (l : ℕ)
      (e : (G.side s).graph r l j) : False :=
    hUnused ((G.covers_active r b s hs j).mp ⟨l,e⟩)
  let hP (s : Bool) (hs : activeAt k r b s)
      (par : ParentSpec r) (hc : (scheduleNode S r).parent=some par) :
      (G.side s).graph par.rank.1 (par.parent i) (par.parent j) :=
    (hiPar par hc).symm ▸ hu s hs par hc
  let B := G.insertFresh r b i j hI hJ hP
  have hSub : B.Includes G := G.insertFresh_includes r b i j hI hJ hP
  refine ⟨B,hSub,G.scored_extendFromNew B p W hScore hSub ?_,
    G.insertFresh_preserves_pathReady W hPath r b i j hI hJ hP hBelow,
    ⟨i,Or.inr ⟨Or.inl rfl,rfl,rfl,rfl⟩⟩⟩
  intro s test ht hNow hOld
  obtain ⟨hs,hMention⟩ := G.newRead_mentions_inserted r b i j hI hJ hP s test hNow hOld
  have hValue : (test.reassignSource (G.pick s)).sourceHolds (readSide z s) :=
    G.pullbackTarget_score d s test (hTruth s test ht)
  cases test with
  | base t he _ j' n v =>
    have hE : (r,j)=(t,j') := List.mem_singleton.mp hMention
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hE
    have hN : n<N := readDepth_lt W s _ ht
    have hp := pay he _ (requestedPayload_mem z r he b old N n hN)
    change occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
      (.base s r he (B.pick s r j)) n=v
    rw [G.insertFresh_pick_new r b i j hI hJ hP s hs,raw_base_active p r he b s i hs,hp,
      ←raw_base_active z r he b s old hs, ←(show G.pick s r j=old from G.pick_active r b s hs j)]
    exact hValue
  | bit q t he _ j' _ m v =>
    have hPair : (r,j)=(t,j') ∨ (r,j)=(q,m) := by
      simpa [PrintedRawFiniteRead.targetSlots] using hMention
    have hqT : q≠t := fun e=>(ne_of_lt (lt_add_one q.1)) (he.trans (congrArg Subtype.val e).symm).symm
    rcases hPair with hE|hE
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hE
      have hc : G.Covers s (q,m) := G.cover_before_other r b i j hI hJ hP s _ hqT
        (hNow _ (by simp [PrintedRawFiniteRead.targetSlots]))
      have hPick := G.pick_eq_of_Includes B hSub s (q,m) hc
      let port := G.lowerPort z r b j (⟨q,he⟩,s,G.pick s q m)
      have hPort : port∈G.lowerPorts z r b j := by
        apply List.mem_map_of_mem
        exact (G.mem_enumeratePorts r b (fun q : LowerRank r => q.1) ⟨q,he⟩ s _).mpr
          ⟨hs,G.mem_sourceSet s q _ m (G.graph_pick _ _ hc)⟩
      have H := lo port hPort
      change occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
        (.bit s q r he i (G.pick s q m))=
        occurrenceReadRaw printedRawReaderSpec S k (allRead S k z)
          (.bit s q r he old (G.pick s q m)) at H
      change occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
        (.bit s q r he (B.pick s r j) (B.pick s q m))=v
      rw [G.insertFresh_pick_new r b i j hI hJ hP s hs,hPick,H,←(show G.pick s r j=old from G.pick_active r b s hs j)]
      exact hValue
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hE
      have hc : G.Covers s (t,j') := G.cover_before_other r b i j hI hJ hP s _ hqT.symm
        (hNow _ (by simp [PrintedRawFiniteRead.targetSlots]))
      have hPick := G.pick_eq_of_Includes B hSub s (t,j') hc
      let port := G.upperPort z r b j (⟨t,he⟩,s,G.pick s t j')
      have hPort : port∈G.upperPorts z r b j := by
        apply List.mem_map_of_mem
        exact (G.mem_enumeratePorts r b (fun q : UpperRank r => q.1) ⟨t,he⟩ s _).mpr
          ⟨hs,G.mem_sourceSet s t _ j' (G.graph_pick _ _ hc)⟩
      have H := up port hPort
      change occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
        (.bit s r t he (G.pick s t j') i)=
        occurrenceReadRaw printedRawReaderSpec S k (allRead S k z)
          (.bit s r t he (G.pick s t j') old) at H
      change occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
        (.bit s r t he (B.pick s t j') (B.pick s r j))=v
      rw [G.insertFresh_pick_new r b i j hI hJ hP s hs,hPick,H,←(show G.pick s r j=old from G.pick_active r b s hs j)]
      exact hValue
  | path t he i' j' n l m =>
    obtain ⟨hE,hC⟩ := G.next_is_pathEndpoint W hPath r b i j hI hJ hP
      s t he i' j' n l m ht hNow hOld
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hE
    have hPick := G.pick_eq_of_Includes B hSub s _ hC
    have hN : n<N := readDepth_lt W s _ ht
    have H : prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.path b r he i)) =
        prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S k (allRead S k z)
          (.path b r he old)) := by
      apply congrArg (S.words r n)
      funext u
      have huN : u.1<N := (Nat.lt_succ_iff.mp u.2).trans_lt hN
      have huL : u.1<(requestedPrefix z r b old N).length := by
        rw [requestedPrefix_length z r he]
        exact huN
      exact (pa he u.1 huL).trans (requestedPrefix_getElem z r he b old N u.1 huL)
    change prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
      (.path s r he (B.pick s r j)))=B.pick s (scheduleLadder L r he n).1 m
    rw [G.insertFresh_pick_new r b i j hI hJ hP s hs,raw_path_active p r he b s i hs,H,
      ←raw_path_active z r he b s old hs,←(show G.pick s r j=old from G.pick_active r b s hs j),hPick]
    exact hValue

#print axioms FinitePairGraph.extendOneOrdinary

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem requestedParent_canonical (b : Bool) (r : Rank a) (j : ℕ) :
    requestedParent S k (slotFor k b (r,j))=requestedParent S k (b,r,j) := by
  change Option.map (fun p : ParentSpec r=>slotFor k (slotFor k b (r,j)).1
      (p.rank.1,p.parent j)) (scheduleNode S r).parent =
    Option.map (fun p : ParentSpec r=>slotFor k b (p.rank.1,p.parent j)) (scheduleNode S r).parent
  cases h : (scheduleNode S r).parent with
  | none => rfl
  | some par =>
    change some (slotFor k (slotFor k b (r,j)).1 (par.rank.1,par.parent j)) =
      some (slotFor k b (par.rank.1,par.parent j))
    rw [slotFor_slotFor_parent b r par.rank.1 j (par.parent j) par.rank.2]

theorem slotFor_canonical (b : Bool) (r : Rank a) (j : ℕ) :
    (r.1<k.1 → (slotFor k b (r,j)).1=false) := by
  intro hr
  simp [slotFor,hr]

/-- Place all finitely many target requests after the exact old-path
phase. The only extension input is the pointwise legal source trial. -/
theorem FinitePairGraph.ordinary_finish
    (G : FinitePairGraph S k)
    (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (hTrial : OrdinaryTrials S k p)
    (W : Bool→List (PrintedRawFiniteRead L S))
    (hTruth : ∀ s q,q∈W s → q.targetHolds (readSide d s))
    (hScore : G.Scored p W) (hPath : G.PathReady W) :
    ∃ B : FinitePairGraph S k, B.Includes G ∧
      (∀ q∈W false,q.targetHolds (act p B.complete).left) ∧
      (∀ q∈W true,q.targetHolds (act p B.complete).right) := by
  obtain ⟨F,hF,hW⟩ := exists_requestedParentClosed (k:=k) W
  have total (A : FinitePairGraph S k) (hS : A.Scored p W) (hP : A.PathReady W) :
      ∃ B : FinitePairGraph S k, B.Includes A ∧ B.Scored p W ∧
        ∀ x∈F,B.Covers x.1 x.2 := by
    generalize hn : (A.missing F).card=n
    induction n using Nat.strong_induction_on generalizing A with
    | h n IH =>
      by_cases hNone : A.missing F=∅
      · refine ⟨A,fun _ _ _ _ e=>e,hS,fun x hx=>?_⟩
        by_contra hUn
        have he : x∈A.missing F := Finset.mem_filter.mpr ⟨hx,hUn⟩
        rw [hNone] at he
        exact Finset.notMem_empty _ he
      · obtain ⟨⟨b,r,j⟩,hx,hLeast⟩ :=
          Finset.exists_min_image (A.missing F) (fun y=>y.2.1.1) (Finset.nonempty_iff_ne_empty.mpr hNone)
        have hEarlier (y : RequestedSlot a) (hy : y∈F) (hl : y.2.1.1<r.1) :
            A.Covers y.1 y.2 := by
          by_contra h
          exact (not_le_of_gt hl) (hLeast _ (Finset.mem_filter.mpr ⟨hy,h⟩))
        have hPar : A.ParentReady (b,r,j) := fun y hy =>
          hEarlier y (hF _ (Finset.mem_filter.mp hx).1 y hy) (requestedParent_rank_lt _ _ hy)
        have hUn : ¬ A.Covers b (r,j) := (Finset.mem_filter.mp hx).2
        let c := (slotFor k b (r,j)).1
        have hCan : r.1<k.1 → c=false := slotFor_canonical b r j
        have hPar' : A.ParentReady (c,r,j) := by
          intro y hy
          exact hPar y ((requestedParent_canonical b r j).symm ▸ hy)
        have hUn' : ¬ A.Covers c (r,j) := fun he =>hUn ((A.covers_slotFor b (r,j)).mp he)
        have hBelow (s : Bool) (q : PrintedRawFiniteRead L S) (hq : q∈W s)
            (t : Rank a×ℕ) (ht : t∈q.targetSlots) (hr : t.1.1<r.1) : A.Covers s t :=
          (A.covers_slotFor s t).mp (hEarlier _ (hW s q hq t ht) hr)
        obtain ⟨B,hBA,hBS,hBP,hBx⟩ :=
          A.extendOneOrdinary p d hTrial W hTruth hS hP r c j hCan hUn' hPar' hBelow
        have hBx' := (B.covers_slotFor b (r,j)).mp hBx
        have hLt : (B.missing F).card<n := hn ▸ Finset.card_lt_card (A.missing_ssubset B F hBA hx hBx')
        obtain ⟨C,hCB,hC,hAll⟩ := IH _ hLt B hBS hBP rfl
        exact ⟨C,fun s r i j h=>hCB s r i j (hBA s r i j h),hC,hAll⟩
  obtain ⟨B,hSub,hBS,hBC⟩ := total G hScore hPath
  refine ⟨B,hSub,B.scored_certifies p W hBS ?_⟩
  exact fun s q hq t ht => (B.covers_slotFor s t).mp (hBC _ (hW s q hq t ht))

/-- The only remaining density obligation once ordinary trials have
been supplied: honor the chosen finite root matching while moving its
old path continuations into a finite target chart refinement. -/
def IndependentOldPathSeeds
    (p : IndependentPairData (printedDiagramSpec S) k.1) : Prop :=
  ∀ (T : Finset (FiniteAssignment a)) (c : Space (printedDiagramSpec S) k.1), c∈Cylinder T →
    ∀ (U : Set (IndependentPairData (printedDiagramSpec S) k.1)), IsOpen U → Dense U →
      ∃ (G : FinitePairGraph S k) (d : IndependentPairData (printedDiagramSpec S) k.1)
        (W : Bool→List (PrintedRawFiniteRead L S)),
        (∀ e∈T,(G.side e.1).graph e.2.1 e.2.2.1 e.2.2.2) ∧
        (∀ s q,q∈W s → q.targetHolds (readSide d s)) ∧
        (∀ x : IndependentPairData (printedDiagramSpec S) k.1,
          (∀ q∈W false,q.targetHolds x.left) →
          (∀ q∈W true,q.targetHolds x.right) → x∈U) ∧ G.Scored p W ∧ G.PathReady W

theorem independent_finiteExtensionDensity_of_oldPaths_trials
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hTrial : OrdinaryTrials S k p) (hSeed : IndependentOldPathSeeds p) :
    FiniteExtensionDensity p := by
  intro U oU dU T hT
  obtain ⟨c,hc⟩ := hT
  obtain ⟨G,d,W,hG,hTruth,hEnd,hScore,hPath⟩ := hSeed T c hc U oU dU
  obtain ⟨B,hSub,hL,hR⟩ := G.ordinary_finish p d hTrial W hTruth hScore hPath
  refine ⟨B.complete,?_,hEnd _ hL hR⟩
  intro e he
  exact (B.side e.1).complete_matches _ _ _ (hSub _ _ _ _ (hG e he))

#print axioms FinitePairGraph.ordinary_finish
#print axioms independent_finiteExtensionDensity_of_oldPaths_trials

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def FinitePairGraph.NewRank (B G : FinitePairGraph S k) (s : Bool) (r : Rank a) : Prop :=
  ∃ i j,(B.side s).graph r i j ∧ ¬(G.side s).graph r i j

def FinitePairGraph.OldRank (G : FinitePairGraph S k) (s : Bool) (r : Rank a) : Prop :=
  ∃ i j,(G.side s).graph r i j

/-- A stage only inserting rung continuations never acquires a fresh
bit with both ends matched. The condition refers to the actual
old and added ranks on the same endpoint, not to a fictitious joint
roster across the two charts. -/
theorem FinitePairGraph.rungStage_cover_old_bits
    (G B : FinitePairGraph S k)
    (hNC : ∀ s q r,q.1+1=r.1 →
      (B.NewRank G s q → ¬ B.NewRank G s r ∧ ¬ G.OldRank s r) ∧
      (B.NewRank G s r → ¬ B.NewRank G s q ∧ ¬ G.OldRank s q))
    (s : Bool) (q r : Rank a) (h : q.1+1=r.1)
    (i j : ℕ) (hi : B.Covers s (q,i)) (hj : B.Covers s (r,j)) :
    G.Covers s (q,i) ∧ G.Covers s (r,j) := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  by_cases hU : (G.side s).graph q u i
  · refine ⟨⟨u,hU⟩,?_⟩
    by_cases hV : (G.side s).graph r v j
    · exact ⟨v,hV⟩
    · exact False.elim (((hNC s q r h).2 ⟨v,j,hv,hV⟩).2 ⟨u,i,hU⟩)
  · exact False.elim (by
      obtain ⟨hNoNew,hNoOld⟩ := (hNC s q r h).1 ⟨u,i,hu,hU⟩
      by_cases hV : (G.side s).graph r v j
      · exact hNoOld ⟨v,j,hV⟩
      · exact hNoNew ⟨v,j,hv,hV⟩)

theorem FinitePairGraph.rungStage_cover_old_nonrung
    (G B : FinitePairGraph S k) (s : Bool) (r : Rank a) (i : ℕ)
    (hNot : ¬ B.NewRank G s r) (h : B.Covers s (r,i)) : G.Covers s (r,i) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,not_not.mp (fun hOld=> hNot ⟨j,i,hj,hOld⟩)⟩

/-- Correctly initialized finite chart: a rung-only extension with
no neighboring old or new ranks preserves all old raw bits/base data.
For its old path slots we use the actual source and target rung pair,
not a mere eventual path equivalence. -/
theorem FinitePairGraph.score_rungStage
    (G B : FinitePairGraph S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (W : Bool→List (PrintedRawFiniteRead L S)) (hSub : B.Includes G) (hScore : G.Scored p W)
    (hZero : ∀ s r,r.1=0 → ¬ B.NewRank G s r)
    (hLimit : ∀ s r,IsSuccLimit r.1 → ¬ B.NewRank G s r)
    (hNC : ∀ s q r,q.1+1=r.1 →
      (B.NewRank G s q → ¬ B.NewRank G s r ∧ ¬ G.OldRank s r) ∧
      (B.NewRank G s r → ¬ B.NewRank G s q ∧ ¬ G.OldRank s q))
    (hPath : ∀ s r h i j n l m, PrintedRawFiniteRead.path r h i j n l m∈W s →
      ∀ src,(G.side s).graph r src j →
      (B.side s).graph (scheduleLadder L r h n).1
        (prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
          (.path s r h src))) m) :
    B.Scored p W ∧ B.PathReady W := by
  constructor
  · apply G.scored_extendFromNew B p W hScore hSub
    intro s q hq hB hOld
    cases q with
    | base r hr i j n v =>
      have hc := G.rungStage_cover_old_nonrung B s r j (hZero s r hr) (hB _ (by
        simp [PrintedRawFiniteRead.targetSlots]))
      exact False.elim (hOld (by
        intro t ht
        obtain rfl := List.mem_singleton.mp ht
        exact hc))
    | bit r t h i j l m v =>
      obtain ⟨hL,hR⟩ := G.rungStage_cover_old_bits B hNC s r t h m j
        (hB _ (by simp [PrintedRawFiniteRead.targetSlots])) (hB _ (by simp [PrintedRawFiniteRead.targetSlots]))
      exact False.elim (hOld (by
        intro q hq
        simp only [PrintedRawFiniteRead.targetSlots,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · exact hR
        · exact hL))
    | path r h i j n l m =>
      obtain ⟨src,hSrc⟩ := G.rungStage_cover_old_nonrung B s r j (hLimit s r h)
        (hB _ (by simp [PrintedRawFiniteRead.targetSlots]))
      have hMatch := hPath s r h i j n l m hq src hSrc
      have hPick := B.pick_eq_of_graph s r src j (hSub _ _ _ _ hSrc)
      have hRung := B.pick_eq_of_graph s _ _ m hMatch
      change prefixRead n (S.words r n) (occurrenceReadRaw printedRawReaderSpec S k (allRead S k p)
        (.path s r h (B.pick s r j)))=B.pick s (scheduleLadder L r h n).1 m
      rw [hPick,hRung]
  · intro s r hl i j n l m hW hCov
    obtain ⟨src,hSrc⟩ := G.rungStage_cover_old_nonrung B s r j (hLimit s r hl) hCov
    exact ⟨_,hPath _ _ _ _ _ _ _ _ hW _ hSrc⟩

#print axioms FinitePairGraph.score_rungStage

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def FiniteExtensionDensityFor {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (U : Set (IndependentPairData D k)) : Prop :=
  ∀ (F : Finset (FiniteAssignment a)), (Cylinder (D:=D) (k:=k) F).Nonempty →
      ∃ c∈Cylinder F, act p c∈U

theorem reindexings_preimage_dense_of_finiteExtensionDensityFor
    {D : DiagramSpec a} {k : Ordinal.{u}} (p : IndependentPairData D k)
    (U : Set (IndependentPairData D k)) (hExt : FiniteExtensionDensityFor p U) :
    Dense ((act p) ⁻¹' U) := by
  rw [dense_iff_inter_open]
  intro O oO nO
  obtain ⟨f,hf⟩ := nO
  obtain ⟨F,hF,subF⟩ := exists_cylinder_subset_of_mem_open oO hf
  obtain ⟨c,hc,hu⟩ := hExt F ⟨f,hF⟩
  exact ⟨c,subF hc,hu⟩

/-- Target-first sequence: the source only has to satisfy the finite
extension property for these tests, not for all open dense sets. -/
theorem reindexings_meet_fixed_open_bank
    [Countable (Rank a)] {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (U : ℕ→Set (IndependentPairData D k))
    (oU : ∀ n,IsOpen (U n)) (hExt : ∀ n,FiniteExtensionDensityFor p (U n))
    (V : Set (IndependentPairData D k)) (hV : (⋂ n,U n)⊆V) :
    ∃ C : Set (Space D k), IsGδ C ∧ Dense C ∧ C⊆(act p) ⁻¹' V := by
  let _ := space_polish D k
  obtain ⟨C,hC,gC,dC⟩ := mem_residual.mp (show (act p) ⁻¹' V∈residual (Space D k) from by
    apply mem_of_superset (countable_iInter_mem.mpr (fun n =>
      residual_of_dense_open ((oU n).preimage (act_continuous p))
        (reindexings_preimage_dense_of_finiteExtensionDensityFor p _ (hExt n))))
    intro c hc
    exact hV (mem_iInter.mpr (fun n => mem_iInter.mp hc n)))
  exact ⟨C,gC,dC,hC⟩

def IndependentOldPathSeedsFor (p : IndependentPairData (printedDiagramSpec S) k.1)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1)) : Prop :=
  ∀ (T : Finset (FiniteAssignment a)) (c : Space (printedDiagramSpec S) k.1), c∈Cylinder T →
      ∃ (G : FinitePairGraph S k) (d : IndependentPairData (printedDiagramSpec S) k.1)
        (W : Bool→List (PrintedRawFiniteRead L S)),
        (∀ e∈T,(G.side e.1).graph e.2.1 e.2.2.1 e.2.2.2) ∧
        (∀ s q,q∈W s → q.targetHolds (readSide d s)) ∧
        (∀ x : IndependentPairData (printedDiagramSpec S) k.1,
          (∀ q∈W false,q.targetHolds x.left) →
          (∀ q∈W true,q.targetHolds x.right) → x∈U) ∧ G.Scored p W ∧ G.PathReady W

theorem independent_finiteExtensionDensityFor_of_oldPaths_trials
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (hTrial : OrdinaryTrials S k p) (hSeed : IndependentOldPathSeedsFor p U) :
    FiniteExtensionDensityFor p U := by
  intro T hT
  obtain ⟨c,hc⟩ := hT
  obtain ⟨G,d,W,hG,hTruth,hEnd,hScore,hPath⟩ := hSeed T c hc
  obtain ⟨B,hSub,hL,hR⟩ := G.ordinary_finish p d hTrial W hTruth hScore hPath
  refine ⟨B.complete,?_,hEnd _ hL hR⟩
  intro e he
  exact (B.side e.1).complete_matches _ _ _ (hSub _ _ _ _ (hG e he))

#print axioms reindexings_meet_fixed_open_bank
#print axioms independent_finiteExtensionDensityFor_of_oldPaths_trials

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

abbrev RawSource (a : Ordinal.{u}) := PrintedRawPairSource (a:=a)

structure ClosedSourceSupport (S : PrintedSchedule L a) (k : Rank a) where
  slots : Finset (RawSource a)
  shared : ∀ r : Rank a,r.1<k.1→∀ i,(⟨false,r,i⟩ : RawSource a)∈slots ↔
    (⟨true,r,i⟩ : RawSource a)∈slots
  parent : ∀ x∈slots,∀ par : ParentSpec x.rank,(scheduleNode S x.rank).parent=some par →
    (⟨x.side,par.rank.1,par.parent x.index⟩ : RawSource a)∈slots

private def rawPrefixSibling (k : Rank a) : PrintedFiniteSiblingClosure a where
  links d e := d.rank=e.rank ∧ d.index=e.index ∧ (d.side=e.side ∨ d.rank.1<k.1)
  refl d := ⟨rfl,rfl,Or.inl rfl⟩
  trans := by
    intro d e f hd he
    exact ⟨hd.1.trans he.1,hd.2.1.trans he.2.1,by
      rcases hd.2.2 with h|h
      · rcases he.2.2 with h'|h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (hd.1.symm ▸ h')
      · exact Or.inr h⟩
  sameRank h := h.1
  finite d := by
    refine (finite_range (fun b : Bool => (⟨b,d.rank,d.index⟩ : RawSource a))).subset ?_
    intro x hx
    exact ⟨x.side,by cases x; simp_all⟩

theorem exists_closedSourceSupport (S : PrintedSchedule L a) (k : Rank a)
    (F : Finset (FiniteAssignment a)) : ∃ A : ClosedSourceSupport S k,
      ∀ x∈F, (⟨x.1,x.2.1,x.2.2.1⟩ : RawSource a)∈A.slots := by
  let src (x : FiniteAssignment a) : RawSource a := ⟨x.1,x.2.1,x.2.2.1⟩
  obtain ⟨R,hR,hs,hp⟩ := (rawPrefixSibling k).closeFinite S (F.toList.map src)
  exact ⟨⟨R,fun r hr i =>⟨fun h=>hs _ h _ ⟨rfl,rfl,Or.inr hr⟩,
    fun h=>hs _ h _ ⟨rfl,rfl,Or.inr hr⟩⟩,hp⟩,
    fun x hx=>hR _ (List.mem_map_of_mem (Finset.mem_toList.mpr hx))⟩

def ClosedSourceSupport.graphAt (A : ClosedSourceSupport S k)
    (C : Space (printedDiagramSpec S) k.1) : FinitePairGraph S k := by
  let M (s : Bool) (r : Rank a) (i j : ℕ) :=
    (⟨s,r,i⟩ : RawSource a)∈A.slots ∧ (read C s).perm r i=j
  have H (s : Bool) (r : Rank a) : {v : ℕ×ℕ | M s r v.1 v.2}.Finite := by
    let f (z : RawSource a) := (z.index,(read C z.side).perm z.rank z.index)
    refine (A.slots.finite_toSet.image f).subset ?_
    rintro ⟨i,j⟩ ⟨hI,hj⟩
    exact ⟨⟨s,r,i⟩,hI,Prod.ext rfl hj⟩
  refine ⟨fun s=>⟨M s,H s,fun _ _ _ _ h h' => h.2.symm.trans h'.2,
    fun r i j _ h h' => ((read C s).perm r).injective (h.2.trans h'.2.symm),?_⟩,?_⟩
  · intro r i j h p hp
    refine ⟨A.parent _ h.1 p hp,?_⟩
    have hh : parentSpec ((printedDiagramSpec S).shape r)=some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    have e := (read C s).parent r p hh i
    rw [h.2] at e
    exact e.symm
  · intro r hr i j
    have hR := read_agreesBelow C r hr
    exact ⟨fun h=>⟨(A.shared r hr i).mp h.1,hR ▸ h.2⟩,
      fun h=>⟨(A.shared r hr i).mpr h.1,hR.symm ▸ h.2⟩⟩

theorem ClosedSourceSupport.graphAt_iff (A : ClosedSourceSupport S k)
    (C : Space (printedDiagramSpec S) k.1) (s : Bool) (r : Rank a) (i j : ℕ) :
    ((A.graphAt C).side s).graph r i j ↔ (⟨s,r,i⟩ : RawSource a)∈A.slots ∧ (read C s).perm r i=j :=
  Iff.rfl

theorem ClosedSourceSupport.graphAt_increases (A B : ClosedSourceSupport S k)
    (C : Space (printedDiagramSpec S) k.1) (h : A.slots⊆B.slots) :
    (B.graphAt C).Includes (A.graphAt C) := by
  intro s r i j hj
  exact (B.graphAt_iff C s r i j).mpr ⟨h hj.1,hj.2⟩

def readPath (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ) : ℕ→ℕ :=
  occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.path s r h i)

def readPayload (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : r.1=0) (i : ℕ) : PrintedCantor :=
  occurrenceReadRaw printedRawReaderSpec S k (allRead S k p) (.base s r h i)

def WholeTreePathsDistinct (p : IndependentPairData (printedDiagramSpec S) k.1) : Prop :=
  ∀ s t (r : Rank a) (h : IsSuccLimit r.1) i j,
    (s=t ∨ r.1≤k.1) → slotFor k s (r,i)≠slotFor k t (r,j) →
      readPath p s r h i≠readPath p t r h j

theorem readSide_act (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (s : Bool) :
    readSide (act p C) s=(read C s).map (readSide p s) := by
  cases s
  · exact act_left p C
  · exact act_right p C

theorem pathPrefix_at_image (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (s : Bool)
    (r : Rank a) (h : IsSuccLimit r.1) (i n : ℕ) :
    prefixRead n (S.words r n) (readPath (act p C) s r h ((read C s).perm r i)) =
      (read C s).perm (scheduleLadder L r h n).1 (prefixRead n (S.words r n) (readPath p s r h i)) := by
  let R : PrintedRawFiniteRead L S :=
    .path r h i ((read C s).perm r i) n
      (prefixRead n (S.words r n) (readPath p s r h i))
      ((read C s).perm (scheduleLadder L r h n).1 (prefixRead n (S.words r n) (readPath p s r h i)))
  have hR := R.forces_target (readSide p s) (fun q i j=>(read C s).perm q i=j)
    (by constructor <;> rfl) rfl (read C s) (fun _ _ _ h=>h)
  rw [←readSide_act p C s] at hR
  exact hR

#print axioms ClosedSourceSupport.graphAt_iff
#print axioms pathPrefix_at_image

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

abbrev OldPathIndex (A : ClosedSourceSupport S k) :=
  {x : RawSource a // x∈A.slots ∧ IsSuccLimit x.rank.1 ∧ (x.rank.1<k.1→x.side=false)}

instance (A : ClosedSourceSupport S k) : Finite (OldPathIndex A) := by
  let e : OldPathIndex A↪A.slots := ⟨fun i=>⟨i.1,i.2.1⟩,fun _ _ h=>Subtype.ext (congrArg (fun x : A.slots => x.val) h)⟩
  exact Finite.of_injective e e.injective

theorem ClosedSourceSupport.slot_active (A : ClosedSourceSupport S k)
    (r : Rank a) (b s : Bool) (h : activeAt k r b s) (i : ℕ) :
    (⟨s,r,i⟩ : RawSource a)∈A.slots ↔ (⟨b,r,i⟩ : RawSource a)∈A.slots := by
  rcases h with rfl|hr
  · rfl
  · cases s <;> cases b
    · rfl
    · exact A.shared r hr i
    · exact (A.shared r hr i).symm
    · rfl

theorem path_slot_active (r : Rank a) (b : Bool) (i : ℕ) :
    activeAt k r b (slotFor k b (r,i)).1 := by
  by_cases h : r.1<k.1
  · exact Or.inr h
  · exact Or.inl (ite_eq_right h)

def ClosedSourceSupport.pathIndex (A : ClosedSourceSupport S k)
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ)
    (hi : (⟨s,r,i⟩ : RawSource a)∈A.slots) : OldPathIndex A :=
  ⟨⟨(slotFor k s (r,i)).1,r,i⟩,(A.slot_active r s _ (path_slot_active r s i) i).mpr hi,
    h,slotFor_canonical s r i⟩

def OldPathIndex.rung {A : ClosedSourceSupport S k} (x : OldPathIndex A) (n : ℕ) : Rank a :=
  (scheduleLadder L x.val.rank x.prop.2.1 n).1

def OldPathIndex.src {A : ClosedSourceSupport S k}
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (x : OldPathIndex A) (n : ℕ) : ℕ :=
  prefixRead n (S.words x.val.rank n) (readPath p x.val.side x.val.rank x.prop.2.1 x.val.index)

def OldPathIndex.tmp {A : ClosedSourceSupport S k}
    (C : Space (printedDiagramSpec S) k.1)
    (x : OldPathIndex A) : ℕ :=
  (read C x.val.side).perm x.val.rank x.val.index

def ClosedSourceSupport.frozenNew
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) : Finset (RawSource a) :=
  letI : Fintype (OldPathIndex A × Fin (N+1) × Bool) := Fintype.ofFinite _
  ((Finset.univ : Finset (OldPathIndex A × Fin (N+1) × Bool)).filter
    (fun x=>activeAt k (x.1.rung x.2.1.1) x.1.val.side x.2.2)).image
      (fun x=>⟨x.2.2,x.1.rung x.2.1.1,x.1.src p x.2.1.1⟩)

theorem ClosedSourceSupport.mem_frozenNew
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) (x : RawSource a) :
    x∈A.frozenNew p N ↔ ∃ (i : OldPathIndex A) (n : ℕ),n≤N ∧
      activeAt k (i.rung n) i.val.side x.side ∧ x.rank=i.rung n ∧ x.index=i.src p n := by
  let _ : Fintype (OldPathIndex A × Fin (N+1) × Bool) := Fintype.ofFinite _
  constructor
  · intro hx
    obtain ⟨⟨i,n,b⟩,hh,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,n.1,Nat.lt_succ_iff.mp n.2,(Finset.mem_filter.mp hh).2,rfl,rfl⟩
  · rintro ⟨i,n,hn,hs,hr,hi⟩
    refine Finset.mem_image.mpr ⟨(i,⟨n,Nat.lt_succ_of_le hn⟩,x.side),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,?_⟩
    rcases x with ⟨s,r,j⟩
    cases hr
    cases hi
    rfl

theorem oldPath_rung_successor {A : ClosedSourceSupport S k} (x : OldPathIndex A) (n : ℕ) :
    ∃ q : Ordinal.{u},q+1=(x.rung n).1 :=
  S.successors x.val.rank x.prop.2.1 n

theorem oldPath_first_parent {A : ClosedSourceSupport S k} (x : OldPathIndex A) :
    (scheduleNode S (x.rung 0)).parent=none := by
  rw [OldPathIndex.rung,scheduleNode_limitZero]
  rfl

theorem oldPath_succ_parent {A : ClosedSourceSupport S k}
    (p : IndependentPairData (printedDiagramSpec S) k.1) (x : OldPathIndex A) (n : ℕ)
    (par : ParentSpec (x.rung (n+1))) (hp : (scheduleNode S (x.rung (n+1))).parent=some par) :
    par.rank.1=x.rung n ∧ par.parent (x.src p (n+1))=x.src p n := by
  obtain ⟨hl,hE⟩ := scheduleNode_limitLater S x.val.rank x.prop.2.1 n
  change (scheduleNode S (scheduleLadder L x.val.rank x.prop.2.1 (n+1)).1).parent=some par at hp
  rw [hE] at hp
  obtain rfl := Option.some.inj hp
  exact ⟨rfl,by simp only [OldPathIndex.src,prefixRead,Equiv.symm_apply_apply];rfl⟩

def ClosedSourceSupport.freeze (A : ClosedSourceSupport S k)
    (p : IndependentPairData (printedDiagramSpec S) k.1) (N : ℕ) :
    ClosedSourceSupport S k where
  slots := A.slots ∪ A.frozenNew p N
  shared := by
    intro r hr i
    rw [Finset.mem_union,Finset.mem_union,A.shared r hr i,A.mem_frozenNew,A.mem_frozenNew]
    apply or_congr Iff.rfl
    exact ⟨fun ⟨e,n,hn,_,hR,hI⟩=>⟨e,n,hn,Or.inr (hR ▸ hr),hR,hI⟩,
      fun ⟨e,n,hn,_,hR,hI⟩=>⟨e,n,hn,Or.inr (hR ▸ hr),hR,hI⟩⟩
  parent := by
    intro x hx par hp
    rcases Finset.mem_union.mp hx with hOld|hNew
    · exact Finset.mem_union_left _ (A.parent x hOld par hp)
    · obtain ⟨e,n,hn,hs,hr,hi⟩ := (A.mem_frozenNew p N x).mp hNew
      rcases x with ⟨s,r,i⟩
      have hr' : r=e.rung n := hr
      have hi' : i=e.src p n := hi
      subst r
      subst i
      cases n with
      | zero => exact False.elim (by rw [oldPath_first_parent e] at hp;cases hp)
      | succ n =>
        obtain ⟨hR,hI⟩ := oldPath_succ_parent p e n par hp
        apply Finset.mem_union_right
        refine (A.mem_frozenNew p N _).mpr ⟨e,n,(Nat.le_succ _).trans hn,?_,hR,hI⟩
        have hl : (e.rung n).1<(e.rung (n+1)).1 :=
          L.increasing e.val.rank.1 e.prop.2.1 (Nat.lt_succ_self n)
        exact hs.imp_right (fun h=>hl.trans h)

theorem ClosedSourceSupport.oldPath_of_freeze
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) (x : RawSource a) (hx : x∈(A.freeze p N).slots)
    (hl : IsSuccLimit x.rank.1) : x∈A.slots := by
  rcases Finset.mem_union.mp hx with h|h
  · exact h
  · obtain ⟨i,n,_,_,hr,_⟩ := (A.mem_frozenNew p N x).mp h
    obtain ⟨q,hq⟩ := oldPath_rung_successor i n
    exact False.elim (hl.succ_ne q (hq.trans (congrArg Subtype.val hr).symm))

theorem ClosedSourceSupport.graphAt_frozenRung
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (x : OldPathIndex A) (n : ℕ) (hn : n≤N) (s : Bool)
    (hs : activeAt k (x.rung n) x.val.side s) :
    (((A.freeze p N).graphAt C).side s).graph (x.rung n) (x.src p n)
      ((read C s).perm (x.rung n) (x.src p n)) := by
  refine ((A.freeze p N).graphAt_iff _ _ _ _ _).mpr ⟨Finset.mem_union_right _ ?_,rfl⟩
  exact (A.mem_frozenNew p N _).mpr ⟨x,n,hn,hs,rfl,rfl⟩

#print axioms ClosedSourceSupport.freeze
#print axioms ClosedSourceSupport.oldPath_of_freeze

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def OldPathIndex.competes {A : ClosedSourceSupport S k} (x y : OldPathIndex A) : Prop :=
  x≠y ∧ x.val.rank=y.val.rank ∧ (x.val.side=y.val.side ∨ x.val.rank.1≤k.1)

theorem OldPathIndex.slotKey_ne {A : ClosedSourceSupport S k}
    (x y : OldPathIndex A) (h : x≠y) :
    slotFor k x.val.side (x.val.rank,x.val.index)≠slotFor k y.val.side (y.val.rank,y.val.index) := by
  intro e
  obtain ⟨hr,hi,hs⟩ := slotFor_key_eq e
  apply h
  apply Subtype.ext
  have hS : x.val.side=y.val.side := hs.elim id (fun h=> (x.prop.2.2 (hr.symm ▸ h)).trans (y.prop.2.2 h).symm)
  rcases x with ⟨⟨sx,rx,ix⟩,hx⟩
  rcases y with ⟨⟨sy,ry,iy⟩,hy⟩
  cases hr
  cases hi
  cases hS
  rfl

theorem OldPathIndex.source_distinct {A : ClosedSourceSupport S k}
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hP : WholeTreePathsDistinct p) (x y : OldPathIndex A) (h : x.competes y) :
    readPath p x.val.side x.val.rank x.prop.2.1 x.val.index≠
      readPath p y.val.side y.val.rank y.prop.2.1 y.val.index := by
  obtain ⟨hne,hr,hs⟩ := h
  have he := x.slotKey_ne y hne
  exact (by
    have H := hP x.val.side y.val.side x.val.rank x.prop.2.1 x.val.index y.val.index hs
    rcases x with ⟨⟨sx,rx,ix⟩,hx⟩
    rcases y with ⟨⟨sy,ry,iy⟩,hy⟩
    cases hr
    exact H he)

theorem read_perm_agree_at_old {r : Rank a} (C : Space (printedDiagramSpec S) k.1)
    (s t : Bool) (h : s=t ∨ r.1<k.1) : (read C s).perm r=(read C t).perm r := by
  rcases h with rfl|h
  · rfl
  · cases s <;> cases t
    · rfl
    · exact read_agreesBelow C r h
    · exact (read_agreesBelow C r h).symm
    · rfl

theorem OldPathIndex.prefixTmp {A : ClosedSourceSupport S k}
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (x : OldPathIndex A) (n : ℕ) :
    prefixRead n (S.words x.val.rank n)
      (readPath (act p C) x.val.side x.val.rank x.prop.2.1 (x.tmp C)) =
      (read C x.val.side).perm (x.rung n) (x.src p n) :=
  pathPrefix_at_image p C x.val.side x.val.rank x.prop.2.1 x.val.index n

theorem OldPathIndex.tmp_prefix_distinct {A : ClosedSourceSupport S k}
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (x y : OldPathIndex A) (n : ℕ)
    (h : x.competes y) (hDist : prefixRead n (S.words x.val.rank n)
      (readPath p x.val.side x.val.rank x.prop.2.1 x.val.index) ≠
      prefixRead n (S.words x.val.rank n)
        (readPath p y.val.side y.val.rank y.prop.2.1 y.val.index)) :
    prefixRead n (S.words x.val.rank n)
      (readPath (act p C) x.val.side x.val.rank x.prop.2.1 (x.tmp C)) ≠
      prefixRead n (S.words x.val.rank n)
        (readPath (act p C) y.val.side y.val.rank y.prop.2.1 (y.tmp C)) := by
  have hRung : x.rung n=y.rung n := by
    have hr := h.2.1
    rcases x with ⟨⟨sx,rx,ix⟩,hx⟩
    rcases y with ⟨⟨sy,ry,iy⟩,hy⟩
    cases hr
    rfl
  have hAgree := read_perm_agree_at_old (r:=y.rung n) C x.val.side y.val.side
    (h.2.2.imp_right (fun hCut=> (scheduleLadder L y.val.rank y.prop.2.1 n).2.trans_le
      ((congrArg Subtype.val h.2.1) ▸ hCut)))
  have H₁ := x.prefixTmp p C n
  have H₂ := y.prefixTmp p C n
  have hr := h.2.1
  intro he
  apply hDist
  have hf : prefixRead n (S.words x.val.rank n)
      (readPath (act p C) x.val.side x.val.rank x.prop.2.1 (x.tmp C)) =
        prefixRead n (S.words y.val.rank n)
          (readPath (act p C) y.val.side y.val.rank y.prop.2.1 (y.tmp C)) := by
    simpa only [hr] using he
  rw [H₁,H₂,hRung,hAgree] at hf
  simpa only [OldPathIndex.src,hr] using ((read C y.val.side).perm (y.rung n)).injective hf

def freezeDepthSuitable
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) : Prop :=
  (∀ (x : OldPathIndex A) (n : ℕ),N<n → ∀ y∈A.slots,
    (x.rung n).1≠y.rank.1 ∧ (x.rung n).1≠y.rank.1+1 ∧ (x.rung n).1+1≠y.rank.1) ∧
  (∀ (x : OldPathIndex A) (n : ℕ),N<n → k.1<x.val.rank.1 → k.1<(x.rung n).1) ∧
  (∀ x y : OldPathIndex A,x.competes y →
    prefixRead N (S.words x.val.rank N) (readPath p x.val.side x.val.rank x.prop.2.1 x.val.index) ≠
      prefixRead N (S.words x.val.rank N) (readPath p y.val.side y.val.rank y.prop.2.1 y.val.index))

theorem exists_freezeDepth
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (hP : WholeTreePathsDistinct p) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a) :
    ∃ N,freezeDepthSuitable A p N := by
  let B : Set Ordinal.{u} := (fun x : RawSource a=>x.rank.1) '' ↑A.slots
  have hB : B.Finite := A.slots.finite_toSet.image _
  obtain ⟨N,hN⟩ := printedOldPath_freeze_geometry S hc gap
    (fun x : OldPathIndex A=>x.val.rank) (fun x=>x.prop.2.1)
    (fun x=>readPath p x.val.side x.val.rank x.prop.2.1 x.val.index) B hB k
    (fun x y=>x.competes y) (OldPathIndex.source_distinct p hP)
  exact ⟨N,fun x n hn y hy=>(hN n hn.le).2.1 x y.rank.1 ⟨y,hy,rfl⟩,
    fun x n hn hk=>lt_trans (lt_add_of_pos_right _ (by norm_num)) ((hN n hn.le).2.2.1 x hk),
    (hN N le_rfl).2.2.2.1⟩

#print axioms OldPathIndex.tmp_prefix_distinct
#print axioms exists_freezeDepth

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

def ClosedSourceSupport.BottomSection
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) :
    Set (IndependentPairData (printedDiagramSpec S) k.1) :=
  {d | ∀ x∈A.slots,∀ h : x.rank.1=0,
    readPayload d x.side x.rank h ((read C x.side).perm x.rank x.index) =
    readPayload (act p C) x.side x.rank h ((read C x.side).perm x.rank x.index)}

/-- This is exactly the section condition on one fixed open target
at the tuples of old actual bottom payloads. No condition on
Borel choices of unrelated target sets is hidden in it. -/
def FiniteBottomSectionsFor
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1)) : Prop :=
  ∀ (A : ClosedSourceSupport S k) (C : Space (printedDiagramSpec S) k.1)
    (O : Set (IndependentPairData (printedDiagramSpec S) k.1)),
    IsOpen O → (O∩A.BottomSection p C).Nonempty →
      ∃ d∈O, d∈A.BottomSection p C ∧ d∈U

def rawBit (d : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) : Bool :=
  occurrenceReadRaw printedRawReaderSpec S k (allRead S k d) (.bit s q r h i j)

def ClosedSourceSupport.FrozenNeighborhood
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ) :
    Set (IndependentPairData (printedDiagramSpec S) k.1) :=
  {d | (∀ x y : (A.freeze p N).slots, ∀ h : y.val.rank.1+1=x.val.rank.1,
    x.val.side=y.val.side →
      rawBit d x.val.side y.val.rank x.val.rank h
        ((read C x.val.side).perm x.val.rank x.val.index)
        ((read C y.val.side).perm y.val.rank y.val.index) =
      rawBit (act p C) x.val.side y.val.rank x.val.rank h
        ((read C x.val.side).perm x.val.rank x.val.index)
        ((read C y.val.side).perm y.val.rank y.val.index)) ∧
   (∀ x : OldPathIndex A,
      prefixRead N (S.words x.val.rank N) (readPath d x.val.side x.val.rank x.prop.2.1 (x.tmp C)) =
      prefixRead N (S.words x.val.rank N) (readPath (act p C) x.val.side x.val.rank x.prop.2.1 (x.tmp C)))}

theorem continuous_readSide (s : Bool) :
    Continuous (fun p : IndependentPairData (printedDiagramSpec S) k.1=>readSide p s) := by
  cases s
  · exact IndependentPairData.left_continuous _ _
  · exact IndependentPairData.right_continuous _ _

theorem rawBit_test_open (s : Bool) (q r : Rank a) (h : q.1+1=r.1) (i j : ℕ) (v : Bool) :
    IsOpen {d : IndependentPairData (printedDiagramSpec S) k.1 | rawBit d s q r h i j=v} :=
  (PrintedRawFiniteRead.targetHolds_isClopen (.bit q r h i i j j v : PrintedRawFiniteRead L S)).2.preimage
    (continuous_readSide (S:=S) (k:=k) s)

theorem readPath_test_open (s : Bool) (r : Rank a) (h : IsSuccLimit r.1)
    (i n v : ℕ) :
    IsOpen {d : IndependentPairData (printedDiagramSpec S) k.1 |
      prefixRead n (S.words r n) (readPath d s r h i)=v} :=
  (PrintedRawFiniteRead.targetHolds_isClopen (.path r h i i n v v : PrintedRawFiniteRead L S)).2.preimage
    (continuous_readSide (S:=S) (k:=k) s)

theorem ClosedSourceSupport.frozenNeighborhood_open
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ) :
    IsOpen (A.FrozenNeighborhood p C N) := by
  unfold FrozenNeighborhood
  change IsOpen ({d | ∀ x y : (A.freeze p N).slots, ∀ h : y.val.rank.1+1=x.val.rank.1,
      x.val.side=y.val.side →
      rawBit d x.val.side y.val.rank x.val.rank h
        ((read C x.val.side).perm x.val.rank x.val.index)
        ((read C y.val.side).perm y.val.rank y.val.index) =
      rawBit (act p C) x.val.side y.val.rank x.val.rank h
        ((read C x.val.side).perm x.val.rank x.val.index)
        ((read C y.val.side).perm y.val.rank y.val.index)} ∩
    {d | ∀ x : OldPathIndex A,
      prefixRead N (S.words x.val.rank N) (readPath d x.val.side x.val.rank x.prop.2.1 (x.tmp C)) =
      prefixRead N (S.words x.val.rank N) (readPath (act p C) x.val.side x.val.rank x.prop.2.1 (x.tmp C))})
  apply IsOpen.inter
  · simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro x
    apply isOpen_iInter_of_finite
    intro y
    apply isOpen_iInter_of_finite
    intro h
    apply isOpen_iInter_of_finite
    intro hs
    exact rawBit_test_open x.val.side y.val.rank x.val.rank h _ _ _
  · simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro x
    exact readPath_test_open x.val.side x.val.rank x.prop.2.1 (x.tmp C) N _

theorem ClosedSourceSupport.frozenNeighborhood_choose
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (U : Set (IndependentPairData (printedDiagramSpec S) k.1))
    (hU : FiniteBottomSectionsFor p U) :
    ∃ d∈A.FrozenNeighborhood p C N, d∈(A.freeze p N).BottomSection p C ∧ d∈U :=
  hU (A.freeze p N) C _ (A.frozenNeighborhood_open p C N)
    ⟨act p C,⟨⟨fun _ _ _ _=>rfl,fun _=>rfl⟩,fun _ _ _=>rfl⟩⟩

theorem prefixRead_eq_of_deeper (f : ∀ n, (Fin (n+1)→ℕ)≃ℕ)
    {x y : ℕ→ℕ} {n m : ℕ} (h : n≤m)
    (e : prefixRead m (f m) x=prefixRead m (f m) y) :
    prefixRead n (f n) x=prefixRead n (f n) y := by
  by_contra H
  exact printedPrefixRead_ne_after f h H e

#print axioms ClosedSourceSupport.frozenNeighborhood_choose

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

abbrev ActiveOldPaths (A : ClosedSourceSupport S k) (s : Bool) :=
  {x : OldPathIndex A // x.val.rank.1≤k.1 ∨ x.val.side=s}

theorem OldPathIndex.active_rung {A : ClosedSourceSupport S k} {s : Bool}
    (x : ActiveOldPaths A s) (n : ℕ) :
    activeAt k (x.val.rung n) x.val.val.side s :=
  x.prop.elim (fun h=>Or.inr ((scheduleLadder L x.val.val.rank x.val.prop.2.1 n).2.trans_le h))
    (fun h=>Or.inl h.symm)

theorem OldPathIndex.same_tree_when_active {A : ClosedSourceSupport S k}
    {s : Bool} (x y : ActiveOldPaths A s) (hne : x≠y) (hR : x.val.val.rank=y.val.val.rank) :
    x.val.competes y.val := by
  refine ⟨fun e=>hne (Subtype.ext e),hR,?_⟩
  rcases x.prop with h|h
  · exact Or.inr h
  · rcases y.prop with h'|h'
    · exact Or.inr (hR.symm ▸ h')
    · exact Or.inl (h.trans h'.symm)

def ClosedSourceSupport.continuationBank
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N) (s : Bool) :
    PrintedOldPathBank S where
  index := ActiveOldPaths A s
  finite := inferInstance
  rank x := x.val.val.rank
  lim x := x.val.prop.2.1
  source x := readPath p x.val.val.side x.val.val.rank x.val.prop.2.1 x.val.val.index
  target x := readPath d x.val.val.side x.val.val.rank x.val.prop.2.1 (x.val.tmp C)
  separatedAt := N
  srcSeparated x y hne hR := hN.2.2 x.val y.val (OldPathIndex.same_tree_when_active x y hne hR)
  tgtSeparated x y hne hR := by
    have hC := OldPathIndex.same_tree_when_active x y hne hR
    have hS := hN.2.2 x.val y.val hC
    have hX := hD.2 x.val
    have hY := hD.2 y.val
    have hT := x.val.tmp_prefix_distinct p C y.val N hC hS
    intro he
    apply hT
    rw [←hX]
    exact he.trans (congrArg (S.words x.val.val.rank N) ((S.words y.val.val.rank N).injective hY))

theorem ClosedSourceSupport.freeze_no_laterRank
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) (hN : freezeDepthSuitable A p N)
    (x : OldPathIndex A) (n : ℕ) (hn : N<n)
    (y : RawSource a) (hy : y∈(A.freeze p N).slots) : (x.rung n).1≠y.rank.1 := by
  rcases Finset.mem_union.mp hy with h|h
  · exact (hN.1 x n hn y h).1
  · obtain ⟨q,m,hm,_,hr,_⟩ := (A.mem_frozenNew p N y).mp h
    intro e
    have hI : n=m := (S.disjoint _ _ x.prop.2.1 q.prop.2.1 n m
      (e.trans (congrArg Subtype.val hr))).2
    exact (not_le_of_gt hn) (hI.symm ▸ hm)

theorem ClosedSourceSupport.freeze_no_neighbor
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (gap : PrintedWidthTwo (L:=L) a) (N : ℕ) (hN : freezeDepthSuitable A p N)
    (x : OldPathIndex A) (n : ℕ) (hn : N<n)
    (y : RawSource a) (hy : y∈(A.freeze p N).slots) :
    (x.rung n).1≠y.rank.1+1 ∧ (x.rung n).1+1≠y.rank.1 := by
  rcases Finset.mem_union.mp hy with h|h
  · exact (hN.1 x n hn y h).2
  · obtain ⟨q,m,_,_,hr,_⟩ := (A.mem_frozenNew p N y).mp h
    rw [hr]
    exact ⟨fun e=>printedAddressRungs_no_adjacent gap q.val.rank x.val.rank
      q.prop.2.1 x.prop.2.1 m n e.symm,
      printedAddressRungs_no_adjacent gap x.val.rank q.val.rank x.prop.2.1 q.prop.2.1 n m⟩

theorem ClosedSourceSupport.continuation_start
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N : ℕ)
    (hD : d∈A.FrozenNeighborhood p C N) (s : Bool) (x : ActiveOldPaths A s) :
    (((A.freeze p N).graphAt C).side s).graph (x.val.rung N) (x.val.src p N)
      (prefixRead N (S.words x.val.val.rank N) (readPath d x.val.val.side x.val.val.rank
        x.val.prop.2.1 (x.val.tmp C))) := by
  rw [hD.2 x.val,x.val.prefixTmp p C N,read_perm_agree_at_old C x.val.val.side s ((OldPathIndex.active_rung x N).imp_left Eq.symm)]
  exact A.graphAt_frozenRung p C N x.val N le_rfl s (OldPathIndex.active_rung x N)

theorem ClosedSourceSupport.continuation_shared
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N)
    (r : Rank a) (hr : r.1<k.1) (i j : ℕ) :
    (A.continuationBank p d C N hN hD false).forced (N+1) (fun _=>M) r i j ↔
    (A.continuationBank p d C N hN hD true).forced (N+1) (fun _=>M) r i j := by
  have one {s t : Bool} (h : (A.continuationBank p d C N hN hD s).forced (N+1) (fun _=>M) r i j) :
      (A.continuationBank p d C N hN hD t).forced (N+1) (fun _=>M) r i j := by
    obtain ⟨x,n,hn,ht,he,hi,hj⟩ := h
    change x.val.rung n=r at he
    have hx : x.val.val.rank.1≤k.1 := by
      by_contra h
      exact (not_lt_of_ge (hN.2.1 x.val n (Nat.lt_of_succ_le hn) (lt_of_not_ge h)).le)
        (he.symm ▸ hr)
    exact ⟨⟨x.val,Or.inl hx⟩,n,hn,ht,he,hi,hj⟩
  exact ⟨one,one⟩

def ClosedSourceSupport.forceContinuations
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N) :
    FinitePairGraph S k :=
  let G := (A.freeze p N).graphAt C
  let B := fun s=>A.continuationBank p d C N hN hD s
  { side := fun s => (G.side s).extendForced (B s) (N+1) (fun _=>M) (Nat.le_succ _)
      (fun x n hn _ i j h=>A.freeze_no_laterRank p N hN x.val n (Nat.lt_of_succ_le hn)
        ⟨s,x.val.rung n,i⟩ h.1 rfl)
      (fun x n he=>by
        have hEq := Nat.succ.inj he
        subst n
        exact A.continuation_start p d C N hD s x)
    shared := fun r hr i j => or_congr (G.shared r hr i j)
      (A.continuation_shared p d C N M hN hD r hr i j) }

#print axioms ClosedSourceSupport.forceContinuations

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching


namespace InvariantsUniversality.Chapter4.Interval.IndependentMatching
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem ClosedSourceSupport.freeze_contains_old
    (A : ClosedSourceSupport S k) (p : IndependentPairData (printedDiagramSpec S) k.1)
    (N : ℕ) : A.slots⊆(A.freeze p N).slots := fun _ h=>Finset.mem_union_left _ h

theorem ClosedSourceSupport.continuation_includes
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N) :
    (A.forceContinuations p d C N M hN hD).Includes ((A.freeze p N).graphAt C) :=
  fun _ _ _ _ h=>Or.inl h

theorem ClosedSourceSupport.newRank_in_continuation
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N)
    (s : Bool) (r : Rank a)
    (h : (A.forceContinuations p d C N M hN hD).NewRank ((A.freeze p N).graphAt C) s r) :
    ∃ (x : OldPathIndex A) (n : ℕ),N<n ∧ r=x.rung n := by
  obtain ⟨i,j,e,hOld⟩ := h
  obtain ⟨x,n,hn,_,hr,_,_⟩ := e.resolve_left hOld
  exact ⟨x.val,n,Nat.lt_of_succ_le hn,hr.symm⟩

theorem ClosedSourceSupport.continuation_no_adjacency
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ) (gap : PrintedWidthTwo (L:=L) a)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N) :
    let G := (A.freeze p N).graphAt C
    let B := A.forceContinuations p d C N M hN hD
    ∀ s q r,q.1+1=r.1 →
      (B.NewRank G s q → ¬ B.NewRank G s r ∧ ¬ G.OldRank s r) ∧
      (B.NewRank G s r → ¬ B.NewRank G s q ∧ ¬ G.OldRank s q) := by
  dsimp only
  intro s q r h
  have H (t : Rank a) := A.newRank_in_continuation p d C N M hN hD s t
  constructor
  · intro hg
    obtain ⟨x,n,hn,rfl⟩ := H q hg
    constructor
    · intro hg'
      obtain ⟨y,m,_,rfl⟩ := H r hg'
      exact printedAddressRungs_no_adjacent gap x.val.rank y.val.rank x.prop.2.1 y.prop.2.1 n m h
    · rintro ⟨i,j,⟨hI,_⟩⟩
      exact (A.freeze_no_neighbor p gap N hN x n hn _ hI).2 h
  · intro hg
    obtain ⟨x,n,hn,rfl⟩ := H r hg
    constructor
    · intro hg'
      obtain ⟨y,m,_,rfl⟩ := H q hg'
      exact printedAddressRungs_no_adjacent gap y.val.rank x.val.rank y.prop.2.1 x.prop.2.1 m n h
    · rintro ⟨i,j,⟨hI,_⟩⟩
      exact (A.freeze_no_neighbor p gap N hN x n hn _ hI).1 h.symm

theorem pathIndex_side_agreement (A : ClosedSourceSupport S k)
    (p : IndependentPairData (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ)
    (hi : (⟨s,r,i⟩ : RawSource a)∈A.slots) :
    readPath p (A.pathIndex s r h i hi).val.side r h i=readPath p s r h i :=
  raw_path_active p r h s _ i (path_slot_active r s i)

theorem pathIndex_tmp (A : ClosedSourceSupport S k) (C : Space (printedDiagramSpec S) k.1)
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i : ℕ)
    (hi : (⟨s,r,i⟩ : RawSource a)∈A.slots) :
    (A.pathIndex s r h i hi).tmp C=(read C s).perm r i := by
  change (read C (slotFor k s (r,i)).1).perm r i = (read C s).perm r i
  rw [read_perm_agree_at_old C _ _ (path_slot_active r s i)]

theorem ClosedSourceSupport.oldPathContinuations_match
    (A : ClosedSourceSupport S k) (p d : IndependentPairData (printedDiagramSpec S) k.1)
    (C : Space (printedDiagramSpec S) k.1) (N M : ℕ)
    (hN : freezeDepthSuitable A p N) (hD : d∈A.FrozenNeighborhood p C N)
    (s : Bool) (r : Rank a) (h : IsSuccLimit r.1) (i j n m : ℕ) (hn : n≤M)
    (hOld : (((A.freeze p N).graphAt C).side s).graph r i j)
    (hT : prefixRead n (S.words r n) (readPath d s r h j)=m) :
    ((A.forceContinuations p d C N M hN hD).side s).graph (scheduleLadder L r h n).1
      (prefixRead n (S.words r n) (readPath p s r h i)) m := by
  have hi := A.oldPath_of_freeze p N ⟨s,r,i⟩ hOld.1 h
  let x := A.pathIndex s r h i hi
  have hTmp : x.tmp C=j := (pathIndex_tmp A C s r h i hi).trans hOld.2
  have sideAgree (z : IndependentPairData (printedDiagramSpec S) k.1) :
      readPath z x.val.side r h j=readPath z s r h j :=
    raw_path_active z r h s x.val.side j (path_slot_active r s i)
  have hD' : prefixRead N (S.words r N) (readPath d s r h j) =
      prefixRead N (S.words r N) (readPath (act p C) s r h j) := by
    have H := hD.2 x
    change prefixRead N (S.words r N) (readPath d x.val.side r h (x.tmp C)) =
      prefixRead N (S.words r N) (readPath (act p C) x.val.side r h (x.tmp C)) at H
    rw [hTmp,sideAgree,sideAgree] at H
    exact H
  have hSrc : x.src p n=prefixRead n (S.words r n) (readPath p s r h i) :=
    congrArg (prefixRead n (S.words r n)) (pathIndex_side_agreement A p s r h i hi)
  have hAct : activeAt k (x.rung n) x.val.side s := by
    by_cases hr : r.1<k.1
    · exact Or.inr ((scheduleLadder L r h n).2.trans hr)
    · exact Or.inl (ite_eq_right hr).symm
  by_cases hSmall : n≤N
  · apply Or.inl
    have H := A.graphAt_frozenRung p C N x n hSmall s hAct
    have hv := (prefixRead_eq_of_deeper (S.words r) hSmall hD').symm.trans hT
    rw [←hOld.2,pathPrefix_at_image] at hv
    change (((A.freeze p N).graphAt C).side s).graph (scheduleLadder L r h n).1
      (x.src p n) ((read C s).perm (scheduleLadder L r h n).1 (x.src p n)) at H
    rw [hSrc,hv] at H
    exact H
  · apply Or.inr
    have hValid : x.val.rank.1≤k.1 ∨ x.val.side=s := by
      by_cases h : r.1<k.1
      · exact Or.inl h.le
      · exact Or.inr (ite_eq_right h)
    refine ⟨⟨x,hValid⟩,n,Nat.succ_le_of_lt (lt_of_not_ge hSmall),hn,rfl,hSrc,?_⟩
    change prefixRead n (S.words r n) (readPath d x.val.side r h (x.tmp C))=m
    rwa [hTmp,sideAgree]

#print axioms ClosedSourceSupport.continuation_no_adjacency
#print axioms ClosedSourceSupport.oldPathContinuations_match

end
end InvariantsUniversality.Chapter4.Interval.IndependentMatching
