import IU862NativeRationalCaratheodorySeed

/-! Exact finite identities for the Carathéodory family. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5700000
set_option maxRecDepth 6500

theorem tapeMeet_sub {E A : M.obj} (s : M.sub E (IU882.C M)) :
    M.sub (TapeMeet M E A) (IU882.C M) := fun x h => s x ((tapeMeet_spec _ _ _).mp h).1

theorem tapeDiff_sub {E A : M.obj} (s : M.sub E (IU882.C M)) :
    M.sub (ClopenDiff M E A) (IU882.C M) := fun x h => s x ((clopenDiff_spec _ _ _).mp h).1

theorem outerLaw_read {E : M.obj} (v : M.obj) (s : M.sub E (IU882.C M)) :
    read M (OuterLaw M v) E = OuterCandidate M v E :=
  at_read (outerLaw_graph v) ((M.power_spec _ _).mpr s)

theorem diff_union (E A B : M.obj) :
    ClopenDiff M E (TapeUnion M A B) = ClopenDiff M (ClopenDiff M E A) B := by
  apply M.ext
  intro x
  simp only [clopenDiff_spec,tapeUnion_spec]
  exact ⟨fun ⟨e,n⟩ => ⟨⟨e,fun a => n (.inl a)⟩,fun b => n (.inr b)⟩,
    fun ⟨⟨e,a⟩,b⟩ => ⟨e,fun h => h.elim a b⟩⟩

theorem meet_union_left (E A B : M.obj) :
    TapeMeet M E (TapeUnion M A B) = TapeUnion M (TapeMeet M E A) (TapeMeet M (ClopenDiff M E A) B) := by
  apply M.ext
  intro x
  simp only [tapeMeet_spec,tapeUnion_spec,clopenDiff_spec]
  exact ⟨fun ⟨e,ab⟩ => by
    by_cases a : M.mem x A
    · exact .inl ⟨e,a⟩
    · exact .inr ⟨⟨e,a⟩,ab.resolve_left a⟩,
    fun d => d.elim (fun ⟨e,a⟩ => ⟨e,.inl a⟩) (fun ⟨⟨e,_⟩,b⟩ => ⟨e,.inr b⟩)⟩

theorem tape_split_union (E A : M.obj) : TapeUnion M (TapeMeet M E A) (ClopenDiff M E A) = E := by
  apply M.ext
  intro x
  simp only [tapeMeet_spec,tapeUnion_spec,clopenDiff_spec]
  exact ⟨fun d => d.elim And.left And.left,fun e => by
    by_cases a : M.mem x A
    · exact .inl ⟨e,a⟩
    · exact .inr ⟨e,a⟩⟩

theorem outer_split_eq {v A E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (a : Caratheodory M (OuterLaw M v) A) (e : M.sub E (IU882.C M)) :
    OuterCandidate M v E = CutAdd M (OuterCandidate M v (TapeMeet M E A))
      (OuterCandidate M v (ClopenDiff M E A)) := by
  have d := a.2 E e
  rw [outerLaw_read v e,outerLaw_read v (tapeMeet_sub e),outerLaw_read v (tapeDiff_sub e)] at d
  have h := outer_cover_binary w (tapeMeet_sub (A:=A) e) (tapeDiff_sub (A:=A) e)
  rw [tape_split_union] at h
  exact M.ext _ _ fun x => ⟨h x,d x⟩

theorem carath_complement {v A : M.obj} (a : Caratheodory M (OuterLaw M v) A) :
    Caratheodory M (OuterLaw M v) (ClopenDiff M (IU882.C M) A) := by
  refine ⟨tapeDiff_sub (fun _ h => h),?_⟩
  intro E e
  have p : TapeMeet M E (ClopenDiff M (IU882.C M) A) = ClopenDiff M E A := by
    apply M.ext
    intro x
    simp only [tapeMeet_spec,clopenDiff_spec]
    exact ⟨fun ⟨h,_,n⟩ => ⟨h,n⟩,fun ⟨h,n⟩ => ⟨h,e _ h,n⟩⟩
  have q : ClopenDiff M E (ClopenDiff M (IU882.C M) A) = TapeMeet M E A := by
    apply M.ext
    intro x
    simp only [clopenDiff_spec,tapeMeet_spec]
    exact ⟨fun ⟨h,d⟩ => ⟨h,Classical.byContradiction fun n => d ⟨e _ h,n⟩⟩,
      fun ⟨h,a⟩ => ⟨h,fun ⟨_,c⟩ => c a⟩⟩
  rw [p,q,outerLaw_read v (tapeDiff_sub e),outerLaw_read v (tapeMeet_sub e),
    cutAdd_comm (outer_candidate_mem v _) (outer_candidate_mem v _)]
  have h := a.2 E e
  rwa [outerLaw_read v (tapeDiff_sub e),outerLaw_read v (tapeMeet_sub e)] at h

theorem carath_union {v A B : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (a : Caratheodory M (OuterLaw M v) A) (b : Caratheodory M (OuterLaw M v) B) :
    Caratheodory M (OuterLaw M v) (TapeUnion M A B) := by
  refine ⟨fun x e => ((tapeUnion_spec _ _ _).mp e).elim (a.1 _) (b.1 _),?_⟩
  intro E s
  have aa := outer_split_eq w a s
  have bb := outer_split_eq w b (tapeDiff_sub (A:=A) s)
  rw [outerLaw_read v s,outerLaw_read v (tapeMeet_sub s),outerLaw_read v (tapeDiff_sub s),
    meet_union_left,diff_union]
  rw [aa,bb,← cut_add_assoc (outer_candidate_mem v _) (outer_candidate_mem v _) (outer_candidate_mem v _)]
  exact cut_add_mono (outer_candidate_mem v _) (outer_candidate_mem v _)
    (cutAdd_mem (outer_candidate_mem v _) (outer_candidate_mem v _)) (outer_candidate_mem v _)
    (outer_cover_binary w (tapeMeet_sub s) (tapeMeet_sub (tapeDiff_sub s))) (fun _ h => h)

theorem carath_prefix_union {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v)) (n : N M) :
    Caratheodory M (OuterLaw M v) (PrefixUnion M G n) := by
  apply D.ind (r:=fun n => Caratheodory M (OuterLaw M v) (PrefixUnion M G n)) _ _ _ n
  · exact dCaratheodory (V.const _) (vPrefixUnion (V.const G) (Num.norm (V.root M)))
  · rw [prefixUnion_zero]
    exact clopen_caratheodory w (clopen_empty M)
  · intro i h
    have e : PrefixUnion M G (S i) = TapeUnion M (PrefixUnion M G i) (read M G i.v) :=
      M.ext _ _ fun x => (prefixUnion_succ G i (g i).1 x).trans (tapeUnion_spec _ _ x).symm
    rw [e]
    exact carath_union w h (g i)

end IU862.Native.Arithmetic
end
