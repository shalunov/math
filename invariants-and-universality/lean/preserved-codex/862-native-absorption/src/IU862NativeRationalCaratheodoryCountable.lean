import IU862NativeRationalCaratheodoryFinite

/-! Countable Carathéodory closure and countable additivity over the
actual coded disjoint rosters on the internal omega. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6400000
set_option maxRecDepth 6900

def MeetRoster (M : Model.{u}) (E G : M.obj) :=
  InternalGraph M M.omega (fun n => TapeMeet M E (read M G n))

theorem meetRoster_graph (E G : M.obj) :
    GraphOn M M.omega (MeetRoster M E G) (fun n => TapeMeet M E (read M G n)) :=
  internal_graph_spec (vTapeMeet (V.const E) ((V.const G).rd (V.root M)))

theorem meetRoster_read (E G : M.obj) (n : N M) :
    read M (MeetRoster M E G) n.v = TapeMeet M E (read M G n.v) :=
  at_read (meetRoster_graph E G) n.ok

theorem meetRoster_maps {E : M.obj} (G : M.obj) (e : M.sub E (IU882.C M)) :
    Maps M M.omega (M.power (IU882.C M)) (MeetRoster M E G) :=
  maps_of_graph (meetRoster_graph E G) (fun _ _ => (M.power_spec _ _).mpr (tapeMeet_sub e))

theorem disjoint_prefix_meet {E G : M.obj} (g : DisjointRoster M G) (n : N M) :
    TapeMeet M (ClopenDiff M E (PrefixUnion M G n)) (read M G n.v) =
      TapeMeet M E (read M G n.v) := by
  apply M.ext
  intro x
  simp only [tapeMeet_spec,clopenDiff_spec,prefixUnion_spec]
  constructor
  · rintro ⟨⟨h,_⟩,k⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    refine ⟨⟨h,?_⟩,k⟩
    rintro ⟨_,i,ii,hit⟩
    exact g i n ii x ⟨hit,k⟩

theorem disjoint_prefix_diff (E G : M.obj) (n : N M) (h : M.sub (read M G n.v) (IU882.C M)) :
    ClopenDiff M (ClopenDiff M E (PrefixUnion M G n)) (read M G n.v) =
      ClopenDiff M E (PrefixUnion M G (S n)) := by
  rw [← diff_union]
  have e : TapeUnion M (PrefixUnion M G n) (read M G n.v) = PrefixUnion M G (S n) :=
    M.ext _ _ fun x => (tapeUnion_spec _ _ x).trans (prefixUnion_succ G n h x).symm
  rw [e]

theorem finite_outer_partition {v E G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (s : M.sub E (IU882.C M)) (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v))
    (dis : DisjointRoster M G) (n : N M) :
    OuterCandidate M v E =
      CutAdd M (SumTo M (OuterMassBank M v (MeetRoster M E G)) n)
        (OuterCandidate M v (ClopenDiff M E (PrefixUnion M G n))) := by
  let bank := OuterMassBank M v (MeetRoster M E G)
  have m := outerMassBank_maps v (MeetRoster M E G)
  apply D.ind (r:=fun n => OuterCandidate M v E =
    CutAdd M (SumTo M bank n) (OuterCandidate M v (ClopenDiff M E (PrefixUnion M G n)))) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (V.const _).eq (vCutOp false (vSumTo (V.const bank) j)
      (vOuterCandidate (V.const v) (vClopenDiff (V.const E) (vPrefixUnion (V.const G) j))))
  · have q : ClopenDiff M E (PrefixUnion M G 0) = E := by
      rw [prefixUnion_zero]
      exact M.ext _ _ fun x => (clopenDiff_spec _ _ x).trans ⟨And.left,fun h => ⟨h,M.empty_spec _⟩⟩
    rw [sumTo_zero m,q,cutAdd_comm (numerical_zero M) (outer_candidate_mem v _),
      cut_add_zero (outer_candidate_mem v _)]
  · intro j ih
    have h := outer_split_eq w (g j) (tapeDiff_sub (A:=PrefixUnion M G j) s)
    rw [disjoint_prefix_meet dis,disjoint_prefix_diff E G j (g j).1] at h
    rw [sumTo_succ m]
    have k : read M bank j.v = OuterCandidate M v (TapeMeet M E (read M G j.v)) := by
      change read M (OuterMassBank M v (MeetRoster M E G)) j.v = _
      rw [outerMassBank_read,meetRoster_read]
    rw [k,cut_add_assoc (sumTo_mem m j) (outer_candidate_mem v _) (outer_candidate_mem v _),← h]
    exact ih

theorem cut_add_countable_upper {P A B : M.obj}
    (p : Maps M M.omega (NumberCuts M) P) (a : M.mem A (NumberCuts M))
    (h : ∀ n : N M, M.sub (CutAdd M (SumTo M P n) A) B) :
    M.sub (CutAdd M (CountableCutSum M P) A) B := by
  intro x hx
  have lb := countableCutSum_mem p
  have e := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem lb a)).1 _ hx)
  let q := qRead M x
  have qq : cutHas (CutAdd M (CountableCutSum M P) A) q := by rwa [cutHas,e]
  rcases (cutAdd_has lb a q).mp qq with t|t|⟨r,s,rS,sA,l⟩
  · obtain ⟨n,hn⟩ := (countableCutSum_has P x).mp (by rwa [cutHas,e] at t)
    exact h n x (cut_add_increasing (sumTo_mem p n) a x hn)
  · have q := (cutAdd_has (sumTo_mem p 0) a (qRead M x)).mpr (.inr (.inl t))
    exact h 0 x (by rwa [cutHas,e] at q)
  · obtain ⟨n,hn⟩ := (countableCutSum_has P (qCode r)).mp rS
    have q := (cutAdd_has (sumTo_mem p n) a (qRead M x)).mpr (.inr (.inr ⟨r,s,hn,sA,l⟩))
    exact h n x (by rwa [cutHas,e] at q)

theorem carath_disjoint_roster_union (ad : AD M) {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v))
    (d : DisjointRoster M G) : Caratheodory M (OuterLaw M v) (RosterUnion M G) := by
  let U := RosterUnion M G
  refine ⟨fun _ h => ((rosterUnion_spec _ _).mp h).1,?_⟩
  intro E s
  let K := TapeMeet M E U
  let L := ClopenDiff M E U
  let P := OuterMassBank M v (MeetRoster M E G)
  have p := outerMassBank_maps v (MeetRoster M E G)
  have h (n : N M) : M.sub L (ClopenDiff M E (PrefixUnion M G n)) := by
    intro x xl
    obtain ⟨e,no⟩ := (clopenDiff_spec _ _ _).mp xl
    exact (clopenDiff_spec _ _ _).mpr ⟨e,fun t => no (by
      obtain ⟨q,i,_,hi⟩ := (prefixUnion_spec _ _ _).mp t
      exact (rosterUnion_spec _ _).mpr ⟨q,i,hi⟩)⟩
  have bound : M.sub (CutAdd M (CountableCutSum M P) (OuterCandidate M v L)) (OuterCandidate M v E) := by
    apply cut_add_countable_upper p (outer_candidate_mem v L)
    intro i
    rw [finite_outer_partition w s g d i]
    exact cut_add_mono (sumTo_mem p i) (outer_candidate_mem v L) (sumTo_mem p i)
      (outer_candidate_mem v _) (fun _ q => q) (outer_candidate_mono (h i))
  have ksub : M.sub (OuterCandidate M v K) (CountableCutSum M P) := by
    apply numerical_outer_countable_subadd ad w (tapeMeet_sub s) (meetRoster_maps G s)
    intro x e
    obtain ⟨ex,u⟩ := (tapeMeet_spec _ _ _).mp e
    obtain ⟨_,i,ri⟩ := (rosterUnion_spec _ _).mp u
    exact ⟨i,by rw [meetRoster_read,tapeMeet_spec]; exact ⟨ex,ri⟩⟩
  rw [outerLaw_read v s,outerLaw_read v (tapeMeet_sub s),outerLaw_read v (tapeDiff_sub s)]
  exact fun x h => bound x (cut_add_mono (outer_candidate_mem v K) (outer_candidate_mem v L)
    (countableCutSum_mem p) (outer_candidate_mem v L) ksub (fun _ q => q) x h)

def Disjointize (M : Model.{u}) (G : M.obj) :=
  InternalGraph M M.omega (fun n => ClopenDiff M (read M G n) (PrefixUnion M G (asN M n)))

theorem disjointize_graph (G : M.obj) :
    GraphOn M M.omega (Disjointize M G) (fun n => ClopenDiff M (read M G n) (PrefixUnion M G (asN M n))) :=
  internal_graph_spec (vClopenDiff ((V.const G).rd (V.root M))
    (vPrefixUnion (V.const G) (Num.norm (V.root M))))

theorem disjointize_read (G : M.obj) (n : N M) :
    read M (Disjointize M G) n.v = ClopenDiff M (read M G n.v) (PrefixUnion M G n) := by
  rw [at_read (disjointize_graph G) n.ok,asN_v]

theorem disjointize_disjoint {G : M.obj} (g : ∀ i : N M, M.sub (read M G i.v) (IU882.C M)) :
    DisjointRoster M (Disjointize M G) := by
  intro i j ij x
  rw [disjointize_read,disjointize_read,clopenDiff_spec,clopenDiff_spec]
  rintro ⟨⟨a,_⟩,_,no⟩
  exact no ((prefixUnion_spec _ _ _).mpr ⟨g i _ a,i,ij,a⟩)

theorem disjointize_union (G : M.obj) : RosterUnion M (Disjointize M G) = RosterUnion M G := by
  apply M.ext
  intro x
  simp only [rosterUnion_spec,disjointize_read,clopenDiff_spec]
  apply and_congr_right
  intro xc
  constructor
  · rintro ⟨i,h,_⟩
    exact ⟨i,h⟩
  · rintro ⟨i,hit⟩
    obtain ⟨W,ww⟩ := sep M.omega ((V.const x).mem ((V.const G).rd (V.root M)))
    have hw : W ≠ M.empty := fun e => M.empty_spec i.v (e ▸ (ww _).mpr ⟨i.ok,hit⟩)
    obtain ⟨j,hj,min⟩ := M.foundation W hw
    have wj := (ww _).mp hj
    refine ⟨⟨j,wj.1⟩,wj.2,?_⟩
    intro ell
    obtain ⟨_,k,lt,h⟩ := (prefixUnion_spec _ _ _).mp ell
    exact min k.v lt ((ww _).mpr ⟨k.ok,h⟩)

theorem carath_roster_union (ad : AD M) {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v)) :
    Caratheodory M (OuterLaw M v) (RosterUnion M G) := by
  rw [← disjointize_union G]
  apply carath_disjoint_roster_union ad w _ (disjointize_disjoint (fun i => (g i).1))
  intro i
  rw [disjointize_read]
  have k := carath_prefix_union w g i
  have j := carath_complement (carath_union w (carath_complement (g i)) k)
  have e : ClopenDiff M (IU882.C M)
      (TapeUnion M (ClopenDiff M (IU882.C M) (read M G i.v)) (PrefixUnion M G i)) =
        ClopenDiff M (read M G i.v) (PrefixUnion M G i) := by
    apply M.ext
    intro x
    simp only [clopenDiff_spec,tapeUnion_spec]
    exact ⟨fun ⟨q,f⟩ => ⟨Classical.byContradiction fun no => f (.inl ⟨q,no⟩),fun d => f (.inr d)⟩,
      fun ⟨a,n⟩ => ⟨(g i).1 _ a,fun d => d.elim (fun ⟨_,k⟩ => k a) n⟩⟩
  rwa [e] at j

theorem outer_additive_on_disjoint_roster (ad : AD M) {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (p : Maps M M.omega (M.power (IU882.C M)) G)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v)) (d : DisjointRoster M G) :
    OuterCandidate M v (RosterUnion M G) = CountableCutSum M (OuterMassBank M v G) := by
  let U := RosterUnion M G
  have u : M.sub U (IU882.C M) := fun _ h => ((rosterUnion_spec _ _).mp h).1
  apply M.ext
  intro x
  constructor
  · exact numerical_outer_countable_subadd ad w u p (fun x h => ((rosterUnion_spec _ x).mp h).2) x
  · intro h
    obtain ⟨n,k⟩ := (countableCutSum_has _ _).mp h
    have z := finite_outer_partition w u g d n
    have e : OuterMassBank M v (MeetRoster M U G) = OuterMassBank M v G := by
      apply graphOn_eq (outerMassBank_graph _ _) (outerMassBank_graph _ _)
      intro x hx
      let i : N M := ⟨x,hx⟩
      have ver : TapeMeet M U (read M G i.v) = read M G i.v := by
        apply M.ext
        intro t
        rw [tapeMeet_spec]
        exact ⟨And.right,fun e => ⟨(rosterUnion_spec _ _).mpr ⟨(g i).1 _ e,i,e⟩,e⟩⟩
      change OuterCandidate M v (read M (MeetRoster M U G) i.v) = _
      rw [meetRoster_read,ver]
    rw [e] at z
    rw [z]
    exact cut_add_increasing (sumTo_mem (outerMassBank_maps _ _) n) (outer_candidate_mem v _) x k

end IU862.Native.Arithmetic
end
