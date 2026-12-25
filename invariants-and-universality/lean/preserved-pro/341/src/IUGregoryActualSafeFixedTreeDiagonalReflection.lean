import IUGregoryActualDiagonalBaireClosedCode

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open scoped Classical Topology

noncomputable def gregoryRootedTreeCode (T : RootedTree) : Address→Bool :=
  fun w=>decide (w∈T.carrier)

theorem gregoryRootedTreeCode_valid {S T : RootedTree}
    (h : gregoryRootedTreeCode S=gregoryRootedTreeCode T) :
    S.Valid ↔ T.Valid := by
  have same : S.carrier=T.carrier := by
    ext w
    have h' := congrFun h w
    change decide (w∈S.carrier)=decide (w∈T.carrier) at h'
    exact ⟨fun hw=>of_decide_eq_true (h'.symm.trans (decide_eq_true hw)),
      fun hw=>of_decide_eq_true (h'.trans (decide_eq_true hw))⟩
  unfold RootedTree.Valid
  rw [same]

theorem gregoryRootedTreeCode_continuous (T : Baire→RootedTree)
    (node : ∀ w,IsClopen {a | w∈(T a).carrier}) :
    Continuous (fun a=>gregoryRootedTreeCode (T a)) := by
  apply continuous_pi
  intro w
  let f : Baire→Bool := fun a=>gregoryRootedTreeCode (T a) w
  have fibre (b : Bool) : IsOpen {a | f a=b} := by
    cases b
    · simp [f,gregoryRootedTreeCode]
      exact (node w).isClosed.isOpen_compl
    · simpa [f,gregoryRootedTreeCode] using (node w).isOpen
  change Continuous f
  rw [continuous_def]
  intro U _
  have eq : f ⁻¹' U=⋃ b : U,{a | f a=b.val} := by
    ext a
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun h=>⟨⟨f a,h⟩,rfl⟩,fun ⟨b,e⟩=>e.symm ▸ b.property⟩
  rw [eq]
  exact isOpen_iUnion fun b=>fibre b.val

/-- Safe fixed-tree selection at the exact reflected input boundary.
A topologically well-behaved surjective tree presentation need not
have any Borel right inverse. Instead image the analytic bad set into
literal node-bit space, where equality preserves the true WF predicate,
and pull it back along the one continuous diagonal closed-section map. -/
theorem exists_safe_actual_tree_of_bad_parametrized
    (source : Baire→RootedTree) (onto : Surjective source)
    (sourceClopen : ∀ w,IsClopen {a | w∈(source a).carrier})
    (bad : Set Baire)
    (param : bad=∅ ∨ ∃ f : Baire→Baire,Continuous f ∧ range f=bad)
    (badValid : ∀ a∈bad,(source a).Valid) :
    ∃ a : Baire,(source a).Valid ∧ a∉bad := by
  classical
  by_contra fail
  have all (a : Baire) (valid : (source a).Valid) : a∈bad := by
    by_contra notBad
    exact fail ⟨a,valid,notBad⟩
  have badAnalytic : AnalyticSet bad := by
    rw [AnalyticSet]
    exact param
  let W := (fun a=>gregoryRootedTreeCode (source a)) '' bad
  have mW : AnalyticSet W :=
    badAnalytic.image_of_continuous (gregoryRootedTreeCode_continuous source sourceClopen)
  have every (T : RootedTree) : gregoryRootedTreeCode T∈W ↔ T.Valid := by
    constructor
    · rintro ⟨a,ha,eq⟩
      exact (gregoryRootedTreeCode_valid eq).mp (badValid a ha)
    · intro yes
      obtain ⟨a,eq⟩ := onto T
      exact ⟨a,all a (eq.symm ▸ yes),congrArg gregoryRootedTreeCode eq⟩
  let query (a : Baire) := gregoryRootedTreeCode (sectionTree gregoryDiagonalClosed a)
  have cq : Continuous query := gregoryRootedTreeCode_continuous
    (sectionTree gregoryDiagonalClosed) (section_clopen gregoryDiagonalClosed)
  have read : query ⁻¹' W={a : Baire | ¬∃ z : Baire,(a,z)∈gregoryDiagonalClosed} := by
    ext a
    exact (every (sectionTree gregoryDiagonalClosed a)).trans
      ((valid_iff_noBranch _).trans (not_congr (exists_congr
        fun z=>section_branch_iff gregoryDiagonalClosed_isClosed a z)))
  exact gregory_diagonalClosed_complement_projection_not_analytic (read ▸ mW.preimage cq)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.exists_safe_actual_tree_of_bad_parametrized
