import IU861NativePrinted

/-!
A point on the native tape space induces its principal degree law.
The point and every event of its probability graph are objects of the same
model. The disjoint sum argument uses the model's finite initial segments.
-/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 3800

def PointMass (x : Real M) :=
  InternalGraph M (ActualBorel M) fun E => if M.mem x.v E then CutOne M else M.empty

theorem pointMass_graph (x : Real M) :
    GraphOn M (ActualBorel M) (PointMass x)
      (fun E => if M.mem x.v E then CutOne M else M.empty) :=
  internal_graph_spec (V.ite ((V.const x.v).mem (V.root M)) (V.const _) (V.const _))

theorem pointMass_read (x : Real M) {E : M.obj} (h : M.mem E (ActualBorel M)) :
    read M (PointMass x) E = if M.mem x.v E then CutOne M else M.empty :=
  at_read (pointMass_graph x) h

theorem pointMass_maps (x : Real M) :
    Maps M (ActualBorel M) (NumberCuts M) (PointMass x) := by
  apply maps_of_graph (pointMass_graph x)
  intro E _
  split
  · exact cutOne_mem M
  · exact numerical_zero M

theorem pointMass_prefix (x : Real M) {G : M.obj}
    (g : Maps M M.omega (ActualBorel M) G) (d : DisjointRoster M G) (n : N M) :
    SumTo M (Values M (PointMass x) G) n =
      if M.mem x.v (PrefixUnion M G n) then CutOne M else M.empty := by
  let F := Values M (PointMass x) G
  have a : Maps M M.omega (NumberCuts M) F :=
    maps_of_graph (internal_graph_spec ((V.const (PointMass x)).rd ((V.const G).rd (V.root M))))
      (fun i hi => (pointMass_maps x).2 _ (g.2 i hi))
  apply D.ind (r:=fun i => SumTo M F i =
    if M.mem x.v (PrefixUnion M G i) then CutOne M else M.empty) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (vSumTo (V.const F) i).eq
      (V.ite ((V.const x.v).mem (vPrefixUnion (V.const G) i)) (V.const _) (V.const _))
  · rw [sumTo_zero a,prefixUnion_zero,ite_eq_right (M.empty_spec _)]
  · intro i ih
    have b := g.2 _ i.ok
    rw [sumTo_succ a,ih,prefixUnion_succ G i ((actualBorel_spec _).mp b).1]
    unfold F
    rw [values_read,pointMass_read x b]
    by_cases h : M.mem x.v (read M G i.v)
    · have miss : ¬ M.mem x.v (PrefixUnion M G i) := by
        intro old
        obtain ⟨_,j,l,p⟩ := (prefixUnion_spec _ _ _).mp old
        exact d j i l _ ⟨p,h⟩
      rw [ite_eq_right miss,ite_eq_left h,ite_eq_left (Or.inr h),
        cutAdd_comm (numerical_zero M) (cutOne_mem M),cut_add_zero (cutOne_mem M)]
    · rw [ite_eq_right h,or_iff_left h]
      apply cut_add_zero
      split
      · exact cutOne_mem M
      · exact numerical_zero M

theorem pointMass_probability (x : Real M) : BorelProbability M (PointMass x) := by
  have hx : M.mem x.v (IU882.C M) := (C_spec _).mpr ⟨x,rfl⟩
  refine ⟨pointMass_maps x,?_,?_,fun G g d => ?_⟩
  · rw [pointMass_read x (borel_empty M),ite_eq_right (M.empty_spec _)]
  · rw [pointMass_read x (actualBorel_sigma M).2.1,ite_eq_left hx]
  · rw [pointMass_read x ((actualBorel_sigma M).2.2.2 G g)]
    have e : M.mem x.v (RosterUnion M G) ↔ ∃ n : N M, M.mem x.v (PrefixUnion M G n) := by
      rw [rosterUnion_spec,and_iff_right hx]
      constructor
      · rintro ⟨i,a⟩
        exact ⟨S i,(prefixUnion_spec _ _ _).mpr ⟨hx,i,next i,a⟩⟩
      · rintro ⟨n,a⟩
        obtain ⟨_,i,_,b⟩ := (prefixUnion_spec _ _ _).mp a
        exact ⟨i,b⟩
    apply M.ext
    intro z
    rw [e,countableCutSum_has]
    simp only [pointMass_prefix x g d]
    constructor
    · split
      · rename_i h
        obtain ⟨i,p⟩ := h
        exact fun a => ⟨i,by rwa [ite_eq_left p]⟩
      · exact fun a => (M.empty_spec _ a).elim
    · rintro ⟨i,a⟩
      by_cases h : M.mem x.v (PrefixUnion M G i)
      · rw [ite_eq_left (Exists.intro i h)]
        rwa [ite_eq_left h] at a
      · rw [ite_eq_right h] at a
        exact (M.empty_spec _ a).elim

private theorem point_mem (x z : M.obj) : M.mem z (M.pair x x) ↔ z = x :=
  (M.pair_spec _ _ _).trans or_self_iff

theorem point_borel (x : Real M) : M.mem (M.pair x.v x.v) (ActualBorel M) := by
  let E := ClopenDiff M (IU882.C M) (M.pair x.v x.v)
  have o : ModelOpen M E := by
    refine ⟨fun z h => ((clopenDiff_spec _ _ _).mp h).1,fun y hy => ?_⟩
    have ne : y.v ≠ x.v :=
      fun e => ((clopenDiff_spec _ _ _).mp hy).2 ((point_mem _ _).mpr e)
    have missing : ¬ ∀ i : N M, bit y i = bit x i :=
      fun a => ne (congrArg Real.v (Real.by_bit a))
    obtain ⟨i,hi⟩ := not_forall.mp missing
    refine ⟨S i,fun z h => (clopenDiff_spec _ _ _).mpr
      ⟨(C_spec _).mpr ⟨z,rfl⟩,fun hz => ?_⟩⟩
    obtain rfl := Real.ext ((point_mem _ _).mp hz)
    exact hi (h i (next i))
  have e : ClopenDiff M (IU882.C M) E = M.pair x.v x.v := by
    apply M.ext
    intro z
    unfold E
    rw [clopenDiff_spec,clopenDiff_spec,point_mem]
    constructor
    · exact fun h => byContradiction fun n => h.2 ⟨h.1,n⟩
    · rintro rfl
      exact ⟨(C_spec _).mpr ⟨x,rfl⟩,fun h => h.2 rfl⟩
  exact e ▸ (actualBorel_sigma M).2.2.1 _ (actualBorel_open o)

/-- Dirac mass represents every principal law at the corresponding degree. -/
theorem pointMass_represents (x : Real M) {W : M.obj}
    (w : ∀ A, M.sub A (Deg M) → (M.mem A W ↔ M.mem (degree x) A)) :
    RowRepresentsDegreeLaw M (PointMass x) W := by
  intro A s
  rw [w _ s]
  constructor
  · intro h
    refine ⟨_,point_borel x,?_,fun y hy => ?_⟩
    · rw [pointMass_read x (point_borel x),ite_eq_left ((point_mem _ _).mpr rfl)]
    · have e : y = x := Real.ext ((point_mem _ _).mp hy)
      rwa [e]
  · rintro ⟨E,b,e,h⟩
    apply h
    rw [pointMass_read x b] at e
    exact byContradiction fun miss => zero_cut_ne_one M ((ite_eq_right miss).symm.trans e)

theorem principal_degree_representation {d W : M.obj} (hd : M.mem d (Deg M))
    (w : ∀ A, M.sub A (Deg M) → (M.mem A W ↔ M.mem d A)) :
    ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  obtain ⟨x,rfl⟩ := (deg_spec _).mp hd
  exact ⟨PointMass x,pointMass_probability x,pointMass_represents x w⟩

theorem degree_point_exists {d : M.obj} (hd : M.mem d (Deg M)) :
    ∃ W μ, Ultra M (Deg M) W ∧ (∀ A, M.sub A (Deg M) → (M.mem A W ↔ M.mem d A)) ∧
      BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  obtain ⟨W,u,w⟩ := dirac_exists hd
  obtain ⟨μ,p,r⟩ := principal_degree_representation hd w
  exact ⟨W,μ,u,w,p,r⟩

theorem nonpointfree_representation {W : M.obj} (w : Ultra M (Deg M) W)
    (h : ¬ PointFree M W) :
    ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W := by
  rw [pointFree_iff_no_singleton w] at h
  obtain ⟨d,hd⟩ := not_forall.mp h
  have singleton := not_not.mp hd
  have atd : M.mem d (Deg M) := w.sub singleton _ ((point_mem _ _).mpr rfl)
  apply principal_degree_representation atd
  intro A s
  constructor
  · intro a
    have hit := w.combine ((w.big_iff (w.sub singleton)).mpr singleton)
      ((w.big_iff s).mpr a) (r:=fun _ => M.mem d A) (fun x _ hx ha => (point_mem _ _).mp hx ▸ ha)
    exact (w.witness hit).choose_spec.2
  · exact fun a => w.up singleton s (fun x hx => by rwa [(point_mem _ _).mp hx])

theorem pointfree_of_unrepresented {W : M.obj} (w : Ultra M (Deg M) W)
    (h : ¬ ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ W) :
    PointFree M W :=
  byContradiction fun e => h (nonpointfree_representation w e)

end IU862.Native.Bridge
end
