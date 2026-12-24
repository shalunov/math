import IUPrintedTypedPairedLocalMonotoneStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def TypedPairFinitePackets.BelowMotion {a : Ordinal.{u}}
    (A M : TypedPairFinitePackets a) : Prop :=
  ∀ c i j, (i,j)∈(A.cell c).graph → (M.cell c).perm i=j

theorem TypedPairFinitePackets.belowOwnMotion {a : Ordinal.{u}} (B : TypedPairFinitePackets a) :
    B.BelowMotion B := fun c _ _ h => (B.cell c).perm_matches h

theorem TypedPairFinitePackets.recordMotionCell {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M)
    (c : PrintedLocalMatchCell a) (i : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
      (i,(M.cell c).perm i)∈(C.cell c).graph := by
  let j := (M.cell c).perm i
  change ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧ (i,j)∈(C.cell c).graph
  by_cases h : (i,j)∈(B.cell c).graph
  · exact ⟨B,fun _ => Finset.Subset.refl _,hB,h⟩
  have hi : i∉(B.cell c).domain := by
    intro hx
    change i∈(B.cell c).graph.image Prod.fst at hx
    obtain ⟨⟨s,t⟩,hst,he⟩ := Finset.mem_image.mp hx
    change s=i at he
    subst s
    have ht : j=t := hB c i t hst
    exact h (ht.symm ▸ hst)
  have hj : j∉(B.cell c).range := by
    intro hx
    change j∈(B.cell c).graph.image Prod.snd at hx
    obtain ⟨⟨s,t⟩,hst,he⟩ := Finset.mem_image.mp hx
    change t=j at he
    subst t
    have he := (M.cell c).perm.injective (hB c s j hst)
    subst s
    exact h hst
  refine ⟨B.insertFresh c i j hi hj,B.insertFresh_monotone c i j hi hj,?_,
    B.insertFresh_contains c i j hi hj⟩
  intro d s t he
  simp only [insertFresh, ofCells_read] at he
  by_cases hdc : d=c
  · subst d
    rw [Function.update_self] at he
    rcases Finset.mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rfl
    · exact hB c s t he
  · rw [Function.update_of_ne hdc] at he
    exact hB d s t he

theorem TypedPairFinitePackets.includes_trans {a : Ordinal.{u}}
    {A B C : TypedPairFinitePackets a} (h : B.Includes A) (h' : C.Includes B) : C.Includes A :=
  fun c => (h c).trans (h' c)

theorem TypedPairFinitePackets.recordTwoMotionCells {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M)
    (c d : PrintedLocalMatchCell a) (i j : ℕ) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
      (i,(M.cell c).perm i)∈(C.cell c).graph ∧
      (j,(M.cell d).perm j)∈(C.cell d).graph := by
  obtain ⟨G,hBG,hG,hc⟩ := B.recordMotionCell M hB c i
  obtain ⟨C,hGC,hC,hd⟩ := G.recordMotionCell M hG d j
  exact ⟨C,includes_trans hBG hGC,hC,hGC c hc,hd⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2700000 in
theorem TypedPairFinitePackets.recordCompletedChild {a : Ordinal.{u}}
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M)
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (p : ℕ)
    (u : (P.childAt k r s).Digit) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
      C.legalLocalGraph P k r s p u (M.childPerm P k r s p u) := by
  by_cases h₀ : r.1<k.1
  · let e : (P.childAt k r s).Digit≃ℕ := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s h₀))
    obtain ⟨C,hBC,hC,hc⟩ := B.recordMotionCell M hB (.prefixCell r p) (e u)
    refine ⟨C,hBC,hC,?_⟩
    unfold legalLocalGraph childPerm
    rw [dite_eq_left h₀,dite_eq_left h₀]
    change (e u,e (e.symm ((M.commonPrefix r p).perm (e u))))∈(C.commonPrefix r p).graph
    rw [e.apply_symm_apply]
    exact hc
  by_cases h₁ : r=k
  · subst r
    let h := show P.childAt k k s=.split (P.privatePart s) by simp [PairWindowSpec.childAt]
    let e : (P.childAt k k s).Digit≃SplitChildDigit (P.privatePart s) := Equiv.cast (congrArg PairChildSpec.Digit h)
    have wrap (C : TypedPairFinitePackets a) :
        C.legalLocalGraph P k k s p u (M.childPerm P k k s p u) ↔
        finiteTypedSplitGraph (C.commonSplit p) (C.privateSplit s p) (e u)
          (typedSplitChildPermutation (P.privatePart s) (M.commonSplit p) (M.privateSplit s p) (e u)) := by
      unfold legalLocalGraph childPerm
      rw [dite_eq_right (lt_irrefl _),dite_eq_left rfl,dite_eq_right (lt_irrefl _),dite_eq_left rfl]
      change finiteTypedSplitGraph _ _ (e u) (e (e.symm _)) ↔ _
      rw [e.apply_symm_apply]
      rfl
    match hm : e u with
    | ⟨Sum.inl i,hi⟩ =>
      obtain ⟨C,hBC,hC,hc⟩ := B.recordMotionCell M hB (.shared p) i
      refine ⟨C,hBC,hC,(wrap C).2 ?_⟩
      rw [hm]
      exact hc
    | ⟨Sum.inr i,hi⟩ =>
      obtain ⟨C,hBC,hC,hc⟩ := B.recordMotionCell M hB (.privateCell s p) i
      refine ⟨C,hBC,hC,(wrap C).2 ?_⟩
      rw [hm]
      exact hc
  by_cases h₂ : r.1=k.1+1
  · let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))
    let sig := fun b=> !(P.privatePart b)
    generalize hdata : e u = d
    obtain ⟨kind,i,m⟩ := d
    have put (C : TypedPairFinitePackets a) :
        (∃ t : ActiveClassKind P.occurs s, ∃ i j : ℕ, (i,j)∈(C.firstClasses p t.1).graph ∧
          ((∃ h : sig s=true, ∃ m : printedMemberOnSide t.1 sig s,
             e u=⟨t,i,m⟩ ∧
             typedClassChildPermutation P.occurs sig s (M.firstClasses p) (M.firstMembers s p) (e u)=⟨t,j,m⟩) ∨
           ∃ h : sig s=false, ∃ l m, (l,m)∈(C.firstMembers s p t.1 i).graph ∧
             e u=⟨t,i,classMemberRaw t.1 sig s t.2.2 h l⟩ ∧
             typedClassChildPermutation P.occurs sig s (M.firstClasses p) (M.firstMembers s p) (e u)=
                 ⟨t,j,classMemberRaw t.1 sig s t.2.2 h m⟩)) →
          C.legalLocalGraph P k r s p u (M.childPerm P k r s p u) := by
      intro hc
      unfold legalLocalGraph childPerm
      rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂,
          dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂]
      have hgate :
          e ((e.trans ((typedClassChildPermutation P.occurs sig s (M.firstClasses p) (M.firstMembers s p)).trans e.symm)) u) =
            typedClassChildPermutation P.occurs sig s (M.firstClasses p) (M.firstMembers s p) (e u) :=
        equiv_apply_conjugate e _ u
      simp only [show (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r h₂ s))) = e from rfl]
      rw [hgate]
      exact hc
    let j := (M.firstClasses p kind.1).perm i
    by_cases hS : sig s=true
    · obtain ⟨C,hBC,hC,hc⟩ := B.recordMotionCell M hB (.firstClass p kind.1) i
      refine ⟨C,hBC,hC,put C ⟨kind,i,j,hc,Or.inl ⟨hS,m,hdata,?_⟩⟩⟩
      rw [hdata]
      change (⟨kind,j,typedClassMemberPermutation kind.1 sig s kind.2.2
        (M.firstMembers s p kind.1 i) m⟩ : FirstSuccessorChildDigit P.occurs sig s)=⟨kind,j,m⟩
      rw [typedClassMemberPermutation,dite_eq_left hS]
      rfl
    · have hp : sig s=false := Bool.eq_false_of_not_eq_true hS
      let raw := classMemberRaw kind.1 sig s kind.2.2 hp
      let l := raw.symm m
      let n := (M.firstMembers s p kind.1 i).perm l
      obtain ⟨C,hBC,hC,hc,hd⟩ := B.recordTwoMotionCells M hB
        (.firstClass p kind.1) (.firstMember s p kind.1 i) i l
      have hm : m=raw l := (raw.apply_symm_apply _).symm
      refine ⟨C,hBC,hC,put C ⟨kind,i,j,hc,Or.inr ⟨hp,l,n,hd,?_,?_⟩⟩⟩
      · rw [hdata,hm]
      · rw [hdata]
        change (⟨kind,j,typedClassMemberPermutation kind.1 sig s kind.2.2
          (M.firstMembers s p kind.1 i) m⟩ : FirstSuccessorChildDigit P.occurs sig s)=⟨kind,j,raw n⟩
        rw [typedClassMemberPermutation,dite_eq_right hS]
        rfl
  by_cases h₃ : r.1=k.1+2 ∧ P.extra s=true
  · let e := Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))
    obtain ⟨C,hBC,hC,hc,hd⟩ := B.recordTwoMotionCells M hB
      (.extraClass s p) (.extraMember s p (e u).1) (e u).1 (e u).2
    refine ⟨C,hBC,hC,?_⟩
    unfold legalLocalGraph childPerm
    rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃,
        dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃]
    have hgate :
        e ((e.trans ((typedExtraChildPermutation (M.extraClasses s p) (M.extraMembers s p)).trans e.symm)) u) =
          typedExtraChildPermutation (M.extraClasses s p) (M.extraMembers s p) (e u) :=
      equiv_apply_conjugate e _ u
    simp only [show (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r h₃.1 s h₃.2))) = e from rfl]
    rw [hgate]
    exact ⟨hc,hd⟩
  · let h := show P.childAt k r s=.plain by
        have ne : r.1≠k.1 := fun hh=>h₁ (Subtype.ext hh)
        simp [PairWindowSpec.childAt,ne,h₂,h₃]
    let e := Equiv.cast (congrArg PairChildSpec.Digit h)
    obtain ⟨C,hBC,hC,hc⟩ := B.recordMotionCell M hB (.ordinary s r p) (e u)
    refine ⟨C,hBC,hC,?_⟩
    unfold legalLocalGraph childPerm
    rw [dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃,
        dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃]
    have hgate :
        e ((e.trans ((M.ordinary s r p).perm.trans e.symm)) u) = (M.ordinary s r p).perm (e u) :=
      equiv_apply_conjugate e _ u
    change (e u,e ((e.trans ((M.ordinary s r p).perm.trans e.symm)) u)) ∈ (C.ordinary s r p).graph
    rw [hgate]
    exact hc


structure PrintedRawPairSource {a : Ordinal.{u}} where
  side : Bool
  rank : Rank a
  index : ℕ

theorem TypedPairFinitePackets.recordTemporaryRawRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B M : TypedPairFinitePackets a) (hB : B.BelowMotion M)
    (Q : List (PrintedRawPairSource (a:=a))) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.BelowMotion M ∧
      ∀ d∈Q, C.legalLocalGraph P k d.rank d.side
        (pairRawParentKey P S k d.rank d.side d.index)
        (actualPairRankPosition S P k d.rank d.side d.index).2
        (actualPairRankPosition S P k d.rank d.side ((M.installedReindex P S k d.side).perm d.rank d.index)).2 := by
  induction Q generalizing B with
  | nil => exact ⟨B,fun _=>Finset.Subset.refl _,hB,by simp⟩
  | cons d tail ih =>
     obtain ⟨C,hBC,hC,hc⟩ := B.recordCompletedChild M hB P k d.rank d.side
       (pairRawParentKey P S k d.rank d.side d.index)
       (actualPairRankPosition S P k d.rank d.side d.index).2
     obtain ⟨G,hCG,hG,hg⟩ := ih C hC
     refine ⟨G,includes_trans hBC hCG,hG,?_⟩
     intro e he
     rcases List.mem_cons.mp he with rfl|hTail
     · rw [M.installedReindex_child]
       exact legalLocalGraph_mono hCG _ _ _ _ _ _ _ hc
     · exact hg _ hTail

/-- A finite, ancestor-closed list of raw source vertices may be added
    at the targets of one temporary completed paired motion. The
    certificate is in the actual eight packet cells, not a list of
    unsupported global permutations. -/
theorem TypedPairFinitePackets.freezeTemporaryRawRoster {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B : TypedPairFinitePackets a)
    (Q : List (PrintedRawPairSource (a:=a)))
    (hAncestor : ∀ d∈Q, ∀ p : ParentSpec d.rank,
      (scheduleNode S d.rank).parent=some p → ⟨d.side,p.rank.1,p.parent d.index⟩∈Q) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧
      ∀ D : TypedPairFinitePackets a, D.Includes C → ∀ d∈Q,
        (D.installedReindex P S k d.side).perm d.rank d.index =
          (B.installedReindex P S k d.side).perm d.rank d.index := by
  obtain ⟨C,hBC,hC,hc⟩ := B.recordTemporaryRawRoster S P k B B.belowOwnMotion Q
  refine ⟨C,hBC,?_⟩
  intro D hCD
  let G := fun s r i j=> ((⟨s,r,i⟩ : PrintedRawPairSource)∈Q) ∧
    j=(B.installedReindex P S k s).perm r i
  have hG : ∀ s r i j, G s r i j →
      ∀ p : ParentSpec r, (scheduleNode S r).parent=some p → G s p.rank.1 (p.parent i) (p.parent j) := by
    intro s r i j hg p hp
    obtain ⟨hq,rfl⟩ := hg
    have hshape : parentSpec ((printedDiagramSpec S).shape r)=some p := by
      rw [(printedDiagramAddressData S).nodeParent]
      exact hp
    exact ⟨hAncestor _ hq p hp,(B.installedReindex P S k s).parent r p hshape i⟩
  have hChild : ∀ s r i j, G s r i j →
      D.childPerm P k r s (pairRawParentKey P S k r s i) (actualPairRankPosition S P k r s i).2 =
        (actualPairRankPosition S P k r s j).2 := by
    intro s r i j h
    obtain ⟨hin,rfl⟩ := h
    exact D.legalLocalGraph_matches _ _ _ _ _ _ _
      (legalLocalGraph_mono hCD _ _ _ _ _ _ _ (hc ⟨s,r,i⟩ hin))
  intro d hd
  exact D.installedReindex_matches_rosters P S k G hG hChild d.side d.rank d.index _
    ⟨hd,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.recordCompletedChild
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.freezeTemporaryRawRoster
