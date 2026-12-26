import IU1083ProviderSchemas

/-! The public tests for all the non-base blocks are checked on their
original syntax. In each case reduction verifies the actual predicate,
variable positions and scope, including all repeated occurrences. -/
noncomputable section
namespace IU1083.FO.Provider
open IU1082 IU1082.Conventional IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

set_option maxHeartbeats 2000000

theorem graphBlock : ∀ s ∈ graphSentences, Holds s := by
  intro s hs
  simp only [graphSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem poolBlock : ∀ s ∈ poolSentences, Holds s := by
  intro s hs
  simp only [poolSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem moveBlock : ∀ s ∈ moveSentences, Holds s := by
  intro s hs
  simp only [moveSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem syntaxBlock : ∀ s ∈ syntaxSentences, Holds s := by
  intro s hs
  simp only [syntaxSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem hartogsBlock : ∀ s ∈ hartogsSentences, Holds s := by
  intro s hs
  simp only [hartogsSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem decisionBlock : ∀ s ∈ decisionSentences, Holds s := by
  intro s hs
  simp only [decisionSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem nameBlock : ∀ s ∈ nameSentences, Holds s := by
  intro s hs
  simp only [nameSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem powerBlock : ∀ s ∈ powerSentences, Holds s := by
  intro s hs
  simp only [powerSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem sliceBlock : ∀ s ∈ sliceSentences, Holds s := by
  intro s hs
  simp only [sliceSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem prefixBlock : ∀ s ∈ prefixSentences, Holds s := by
  intro s hs
  simp only [prefixSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem edgeBlock : ∀ s ∈ edgeSentences, Holds s := by
  intro s hs
  simp only [edgeSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem certificateBlock : ∀ s ∈ certificateSentences, Holds s := by
  intro s hs
  simp only [certificateSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact collection _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem densityBlock : ∀ s ∈ densitySentences, Holds s := by
  intro s hs
  simp only [densitySentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem markedBlock : ∀ s ∈ markedSentences, Holds s := by
  intro s hs
  simp only [markedSentences,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem extraBlock : ∀ s ∈ Raw.extra, Holds s := by
  intro s hs
  simp only [Raw.extra,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  · exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem recursiveBlock : ∀ s ∈ recursiveSentences, Holds s := by
  intro s hs
  rcases List.mem_append.mp hs with h|h
  · exact poolBlock s h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  cases r <;> exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

theorem tableBlock : ∀ s ∈ tableSentences, Holds s := by
  intro s hs
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
  cases r
  case buildPair => exact replacement _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)
  all_goals exact separation _ (by decide) (by decide) (by decide) (fun _ _ => Iff.rfl)

end IU1083.FO.Provider
