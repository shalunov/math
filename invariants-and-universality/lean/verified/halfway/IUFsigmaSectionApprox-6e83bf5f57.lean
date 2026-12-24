import IUPrintedBoundaryClosedNullIdealStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

def closedNullPrefixRead (c : Σ n : ℕ, Set (BinaryWord n)) : Set Cantor :=
  cantorPrefix c.1 ⁻¹' c.2

theorem closedNullPrefixRead_clopen (c : Σ n : ℕ, Set (BinaryWord n)) :
    IsClopen (closedNullPrefixRead c) := by
  let f : Cantor→BinaryWord c.1 := cantorPrefix c.1
  have hf : Continuous f := continuous_pi fun i=>continuous_apply i.val
  exact ⟨(isClosed_discrete c.2).preimage hf,(isOpen_discrete c.2).preimage hf⟩

theorem closedNull_prefixRead_singleton (x : Cantor) (n : ℕ) :
    closedNullPrefixRead ⟨n,{cantorPrefix n x}⟩=PiNat.cylinder x n := by
  ext y
  change cantorPrefix n y=cantorPrefix n x ↔ y∈PiNat.cylinder x n
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h i hi=>congrFun h ⟨i,hi⟩,fun h=>funext fun i=>h i.val i.isLt⟩

theorem closedNull_cylinder_clopen (x : Cantor) (n : ℕ) :
    IsClopen (PiNat.cylinder x n) := by
  rw [← closedNull_prefixRead_singleton]
  exact closedNullPrefixRead_clopen _

theorem closedNull_cylinder_self (x : Cantor) (n : ℕ) : x∈PiNat.cylinder x n :=
  PiNat.mem_cylinder_iff.2 fun _ _=>rfl

theorem closedNull_cylinder_subset {x y : Cantor} {m n : ℕ}
    (hx : x∈PiNat.cylinder y m) (h : m≤n) : PiNat.cylinder x n⊆PiNat.cylinder y m := by
  intro z hz
  exact PiNat.mem_cylinder_iff.2 fun i hi=>
    ((PiNat.mem_cylinder_iff.1 hz) i (hi.trans_le h)).trans ((PiNat.mem_cylinder_iff.1 hx) i hi)

theorem closedNull_cylinder_eq {x y : Cantor} {n : ℕ}
    (h : x∈PiNat.cylinder y n) : PiNat.cylinder x n=PiNat.cylinder y n := by
  have inv : y∈PiNat.cylinder x n := PiNat.mem_cylinder_iff.2 fun i hi=>((PiNat.mem_cylinder_iff.1 h) i hi).symm
  exact Subset.antisymm (closedNull_cylinder_subset h le_rfl) (closedNull_cylinder_subset inv le_rfl)

def closedNullPrefixEnvelope (K : Set Cantor) (n : ℕ) : Set Cantor :=
  closedNullPrefixRead ⟨n,cantorPrefix n '' K⟩

theorem closedNullPrefixEnvelope_mem {K : Set Cantor} {n : ℕ} {y : Cantor} :
    y∈closedNullPrefixEnvelope K n ↔ ∃ x∈K,y∈PiNat.cylinder x n := by
  change cantorPrefix n y∈cantorPrefix n '' K ↔ _
  refine exists_congr fun x=>and_congr_right fun _=>?_ 
  rw [← closedNull_prefixRead_singleton]
  exact eq_comm

theorem closedNull_clopenProxy (K : Set Cantor) (hK : IsClosed K)
    (ε : ℝ≥0∞) (he : 0<ε) :
    ∃ c : Σ n : ℕ, Set (BinaryWord n), K⊆closedNullPrefixRead c ∧
      fairHaar (SDiff.sdiff (closedNullPrefixRead c) K)<ε := by
  let U := closedNullPrefixEnvelope K
  have incl (n : ℕ) : K⊆U n := fun x hx=>
    closedNullPrefixEnvelope_mem.2 ⟨x,hx,closedNull_cylinder_self x n⟩
  have anti : Antitone U := by
    intro m n h y hy
    obtain ⟨x,hx,hy⟩ := closedNullPrefixEnvelope_mem.1 hy
    exact closedNullPrefixEnvelope_mem.2 ⟨x,hx,closedNull_cylinder_subset (closedNull_cylinder_self x m) h hy⟩
  have fix : ⋂ n,U n=K := by
    ext y
    refine ⟨?_,fun h=>mem_iInter.2 fun n=>incl n h⟩
    intro hy
    by_contra hn
    obtain ⟨n,hV⟩ := cantorCylinder_subset_open hK.isOpen_compl hn
    obtain ⟨x,hx,hy'⟩ := closedNullPrefixEnvelope_mem.1 (mem_iInter.1 hy n)
    have eq := closedNull_cylinder_eq hy'
    exact hV (eq.symm ▸ closedNull_cylinder_self x n) hx
  let D (n : ℕ) := SDiff.sdiff (U n) K
  have antiD : Antitone D := fun _ _ h _ hy=>⟨anti h hy.1,hy.2⟩
  have meas (n : ℕ) : MeasurableSet (D n) :=
    (closedNullPrefixRead_clopen ⟨n,cantorPrefix n '' K⟩).2.measurableSet.diff hK.measurableSet
  have empty : ⋂ n,D n=∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro y hy
    have yy : y∈⋂ n,U n := mem_iInter.2 fun n=>(mem_iInter.1 hy n).1
    rw [fix] at yy
    exact (mem_iInter.1 hy 0).2 yy
  have lim := tendsto_measure_iInter_atTop (μ:=fairHaar) (fun n=>(meas n).nullMeasurableSet)
    antiD ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (Iio_mem_nhds he)).exists
  exact ⟨⟨n,cantorPrefix n '' K⟩,incl n,hn⟩

theorem closedNull_vertical_closed {F : Set (Cantor×Cantor)} (hF : IsClosed F) (x : Cantor) :
    IsClosed (dyadicVerticalSection F x) :=
  hF.preimage (continuous_const.prodMk continuous_id)

/-- A genuine countable clopen approximation cover, with an uncountable
subfamily admitting simultaneously small directed section differences.
No parametrized continuity of positive intersections is asserted. -/
theorem closedNull_tight_uncountable_bank
    {F : Set (Cantor×Cantor)} (hF : IsClosed F) (A : Set Cantor) (hu : ¬A.Countable)
    (ε : ℝ≥0∞) (he : 0<ε) :
    ∃ B⊆A, ¬B.Countable ∧
      ∀ x∈B,∀ y∈B, fairHaar (SDiff.sdiff (dyadicVerticalSection F x) (dyadicVerticalSection F y))≤ε := by
  let V (c : Σ n : ℕ, Set (BinaryWord n)) :=
    {x∈A | dyadicVerticalSection F x⊆closedNullPrefixRead c ∧
      fairHaar (SDiff.sdiff (closedNullPrefixRead c) (dyadicVerticalSection F x))<ε}
  have cover : A⊆⋃ c,V c := by
    intro x hx
    obtain ⟨c,hsub,hdiff⟩ := closedNull_clopenProxy _ (closedNull_vertical_closed hF x) ε he
    exact mem_iUnion.2 ⟨c,hx,hsub,hdiff⟩
  have some' : ∃ c,¬(V c).Countable := by
    by_contra! all
    exact hu ((Set.countable_iUnion all).mono cover)
  obtain ⟨c,hc⟩ := some'
  refine ⟨V c,fun _ h=>h.1,hc,fun x hx y hy=>?_⟩
  have sub : SDiff.sdiff (dyadicVerticalSection F x) (dyadicVerticalSection F y)⊆
      SDiff.sdiff (closedNullPrefixRead c) (dyadicVerticalSection F y) := fun z h=>⟨hx.2.1 h.1,h.2⟩
  exact (measure_mono sub).trans hy.2.2.le

/-- An uncountable set cannot be supported in at most one of the
non-countable clopen cylinders. Two condensation points split it, with
arbitrarily fine prescribed minimum length. -/
theorem closedNull_uncountable_cylinder_split (A : Set Cantor) (hA : ¬A.Countable) (N : ℕ) :
    ∃ (x y : Cantor) (n : ℕ), x∈A ∧ y∈A ∧ N≤n ∧
      Disjoint (PiNat.cylinder x n) (PiNat.cylinder y n) ∧
      ¬(A∩PiNat.cylinder x n).Countable ∧ ¬(A∩PiNat.cylinder y n).Countable := by
  let D (c : Σ n : ℕ, Set (BinaryWord n)) :=
    if (A∩closedNullPrefixRead c).Countable then A∩closedNullPrefixRead c else ∅
  let H := ⋃ c,D c
  have ch : H.Countable := Set.countable_iUnion fun c=>by
    unfold D
    split
    · assumption
    · exact countable_empty
  have big : ¬(SDiff.sdiff A H).Countable := by
    intro h
    exact hA ((h.union ch).mono fun z hz=>by
      by_cases hH : z∈H
      · exact Or.inr hH
      · exact Or.inl ⟨hz,hH⟩)
  have many : ¬(SDiff.sdiff A H).Subsingleton := fun h=>big h.countable
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.1 many
  have hm : ∃ k,x k≠y k := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨k,hk⟩ := hm
  let n := max N (k+1)
  have kn : k<n := (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  have dis : Disjoint (PiNat.cylinder x n) (PiNat.cylinder y n) := Set.disjoint_left.2 fun z zx zy=>
    hk (((PiNat.mem_cylinder_iff.1 zx) k kn).symm.trans ((PiNat.mem_cylinder_iff.1 zy) k kn))
  have keep (z : Cantor) (hz : z∈SDiff.sdiff A H) : ¬(A∩PiNat.cylinder z n).Countable := by
    rw [← closedNull_prefixRead_singleton]
    intro c
    apply hz.2
    refine mem_iUnion.2 ⟨⟨n,{cantorPrefix n z}⟩,?_⟩
    dsimp only [D]
    rw [ite_eq_left c,closedNull_prefixRead_singleton]
    exact ⟨hz.1,closedNull_cylinder_self z n⟩
  exact ⟨x,y,n,hx.1,hy.1,le_max_left _ _,dis,keep x hx,keep y hy⟩

#print axioms closedNull_clopenProxy
#print axioms closedNull_tight_uncountable_bank
#print axioms closedNull_uncountable_cylinder_split
end
end InvariantsUniversality.Chapter4.Eggleston
