import IU11122RecipeEvaluator

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c K H R Q p L U M W A B F J t n m x : V.obj}

/-- Relative complement on every measurable event of this carrier. -/
theorem event_complement_map (rc : Rays V S c) :
    ∃ u, V.Map u c c ∧ ∀ a, V.mem a c → Diff V.toSets S a (V.app u a) := by
  obtain ⟨r,rel⟩ := V.relate c c (V.env S)
    (fun z => Diff V.toSets (z 2) (z 0) (z 1)) (by unfold Diff; int16410)
  change V.Rel c c r (Diff V.toSets S) at rel
  exact select rel (by
    intro a ma
    obtain ⟨b,db⟩ := difference V.laws S a
    exact ⟨b,rc.1.2.2.1 _ _ _ rc.1.2.1 ma db,db⟩)

/-- Q is a graph of recipes. A and B record their open values and
relative closed complements. F is the union of B and J is S minus F. -/
structure RationalLayers (V : ZFCModel.{0}) (S c K H R Q t A B F J : V.obj) : Prop where
  input : V.Map Q V.omega R
  evaluator : RecipeEvaluator V S c K H R t
  opens : V.Map A V.omega c
  applied : ∀ n, V.mem n V.omega → V.app A n = V.app t (V.app Q n)
  runs : ∀ n, V.mem n V.omega → ∃ L, OpenRecipeRun V S c K H (V.app Q n) L (V.app A n)
  closedRows : V.Map B V.omega c
  relative : ∀ n, V.mem n V.omega → Diff V.toSets S (V.app A n) (V.app B n)
  fEvent : V.mem F c
  fUnion : UnionSeq V.toSets B F
  gEvent : V.mem J c
  gDiff : Diff V.toSets S F J
  fTest : ∀ x, V.mem x F ↔ V.mem x S ∧ ∃ n, V.mem n V.omega ∧ ¬ V.mem x (V.app A n)
  gTest : ∀ x, V.mem x J ↔ V.mem x S ∧ ∀ n, V.mem n V.omega → V.mem x (V.app A n)

theorem rational_layers (rc : Rays V S c) (book : OpenBook V S c K H)
    (sp : RecipeSpace V K R) (mq : V.Map Q V.omega R) :
    ∃ t A B F J, RationalLayers V S c K H R Q t A B F J := by
  obtain ⟨t,ev⟩ := recipe_evaluator rc book sp
  obtain ⟨A,ma,ap⟩ := compose_internal mq ev.graph
  obtain ⟨u,mu,read⟩ := event_complement_map rc
  obtain ⟨B,mb,bp⟩ := compose_internal ma mu
  have comp (n) (mn : V.mem n V.omega) : Diff V.toSets S (V.app A n) (V.app B n) := by
    rw [bp _ mn]
    exact read _ (ma.2 _ mn).1
  obtain ⟨F,mf,un⟩ := union_event rc.1 mb
  obtain ⟨J,dj⟩ := difference V.laws S F
  have fTest (x) : V.mem x F ↔ V.mem x S ∧ ∃ n, V.mem n V.omega ∧ ¬ V.mem x (V.app A n) := by
    rw [un]
    constructor
    · rintro ⟨n,mn,h⟩
      obtain ⟨mx,out⟩ := (comp n mn x).mp h
      exact ⟨mx,n,mn,out⟩
    rintro ⟨mx,n,mn,out⟩
    exact ⟨n,mn,(comp n mn x).mpr ⟨mx,out⟩⟩
  refine ⟨t,A,B,F,J,mq,ev,ma,ap,?_,mb,comp,mf,un,rc.1.2.2.1 _ _ _ rc.1.2.1 mf dj,
    dj,fTest,?_⟩
  · intro n mn
    rw [ap _ mn]
    exact ev.run _ (mq.2 _ mn).1
  intro x
  rw [dj,fTest]
  constructor
  · rintro ⟨mx,none⟩
    refine ⟨mx,?_⟩
    intro n mn
    by_contra out
    exact none ⟨mx,n,mn,out⟩
  rintro ⟨mx,all⟩
  exact ⟨mx,fun ⟨_,n,mn,out⟩ => out (all _ mn)⟩

theorem layers_repeat (run : RationalLayers V S c K H R Q t A B F J)
    (mn : V.mem n V.omega) (mm : V.mem m V.omega) (same : V.app Q n = V.app Q m) :
    V.app A n = V.app A m ∧ V.app B n = V.app B m := by
  have eq : V.app A n = V.app A m := by rw [run.applied n mn,run.applied m mm,same]
  refine ⟨eq,V.laws.ext _ _ ?_⟩
  intro x
  rw [run.relative n mn x,run.relative m mm x,eq]

/-- Even a single row consisting exclusively of padding makes the
closed union the full carrier and the intersection empty. -/
theorem layers_pad (run : RationalLayers V S c K H R Q t A B F J)
    (mn : V.mem n V.omega) (pad : ∀ i, V.mem i V.omega → V.app (V.app Q n) i = openPad V) :
    V.app A n = V.empty ∧ V.app B n = S ∧ F = S ∧ J = V.empty := by
  obtain ⟨_,row⟩ := run.runs n mn
  have emp := (row.padded pad).2
  have full : V.app B n = S := by
    apply V.laws.ext
    intro x
    rw [run.relative _ mn x,emp,and_iff_left (V.laws.empty_spec x)]
  have f : F = S := V.laws.ext _ _ (fun x => ⟨fun mx => ((run.fTest x).mp mx).1,
    fun mx => (run.fUnion _).mpr ⟨n,mn,full.symm ▸ mx⟩⟩)
  refine ⟨emp,full,f,empty_bound (V := V) ?_⟩
  intro x mx
  obtain ⟨sx,out⟩ := (run.gDiff x).mp mx
  exact (out (f.symm ▸ sx)).elim

theorem layers_all_full (run : RationalLayers V S c K H R Q t A B F J)
    (full : ∀ n, V.mem n V.omega → V.app A n = S) :
    F = V.empty ∧ J = S := by
  have emp : F = V.empty := by
    apply empty_bound (V := V)
    intro x mx
    obtain ⟨sx,n,mn,out⟩ := (run.fTest x).mp mx
    exact (out ((full _ mn).symm ▸ sx)).elim
  exact ⟨emp,V.laws.ext _ _ fun x => (run.gTest x).trans
    ⟨And.left,fun sx => ⟨sx,fun n mn => (full n mn).symm ▸ sx⟩⟩⟩

end
end IU11122
