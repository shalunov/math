import IU931RefineData
import IU931Mover

/-! Fixed arities of the chain dihypergraphs in Property (IC). -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function MeasureTheory

universe u w

/-- A tuple of distinct vertices with small successive moves and no
single move at the endpoint scale. The arity is r + 2. -/
def HChain (G : Type w) [Group G] [MetricSpace G] {X : Type u} [MulAction G X]
    (k m r : ℕ) : Set (Fin (r+2) → X) :=
  {t | Injective t ∧
    (∀ j : Fin (r+1), move (delta G m) (t j.castSucc) (t j.succ)) ∧
    ¬ move (delta G k) (t 0) (t (Fin.last (r+1)))}

variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]

theorem HChain_antitone (k r : ℕ) : Antitone (fun m => HChain G (X := X) k m r) := by
  intro m n le t ht
  refine ⟨ht.1, fun j => ?_, ht.2.2⟩
  obtain ⟨g,hg,act⟩ := ht.2.1 j
  exact ⟨g,delta_mono le hg,act⟩

theorem HChain_borel [MeasurableSpace X] [MeasurableEq X]
    (hm : ∀ j, MeasurableSet {p : X × X | move (delta G j) p.1 p.2}) (k m r : ℕ) :
    MeasurableSet (HChain G (X := X) k m r) := by
  have pair (a : ℕ) (i j : Fin (r+2)) :
      MeasurableSet {t : Fin (r+2) → X | move (delta G a) (t i) (t j)} :=
    (hm a).preimage (f := fun t : Fin (r+2) → X => (t i, t j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  rw [HChain, ofPred_and, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (pair k 0 (Fin.last (r+1))).compl)
  · simp only [Injective, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).imp
        (MeasurableSet.const (i = j))
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => pair m j.castSucc j.succ

theorem HChain_analytic [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hm : ∀ j, MeasurableSet {p : X × X | move (delta G j) p.1 p.2}) (k m r : ℕ) :
    AnalyticSet (HChain G (X := X) k m r) :=
  (HChain_borel hm k m r).analyticSet

private theorem consecutive_iff {R : X → X → Prop} {r : ℕ} {t : Fin (r+2) → X} :
    (List.ofFn t).IsChain R ↔ ∀ j : Fin (r+1), R (t j.castSucc) (t j.succ) := by
  rw [List.isChain_iff_getElem]
  constructor
  · intro h j
    have e := h j.val (by rw [List.length_ofFn]; exact Nat.succ_lt_succ j.isLt)
    rw [List.getElem_ofFn, List.getElem_ofFn] at e
    exact e
  · intro h j hj
    rw [List.getElem_ofFn, List.getElem_ofFn]
    rw [List.length_ofFn] at hj
    exact h ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem last_of_tuple {r : ℕ} (t : Fin (r+2) → X) :
    (List.ofFn t).getLast? = some (t (Fin.last (r+1))) := by
  rw [List.getLast?_eq_some_getLast (by rw [List.ofFn_succ]; exact List.cons_ne_nil _ _),
    List.getLast_ofFn]
  rfl

/-- Singleton chains are harmless by the identity action. All longer
injective lists are precisely the finite tuples tested by HChain. -/
theorem hIndependent_iff_no_HChain (k m : ℕ) (A : Set X) :
    HIndependent G k m A ↔ ∀ (r : ℕ) (t : Fin (r+2) → X),
      t ∈ HChain G k m r → ¬ ∀ j, t j ∈ A := by
  constructor
  · intro h r t ht all
    have nd := List.nodup_ofFn.mpr ht.1
    have last := last_of_tuple t
    have ch := consecutive_iff.mpr ht.2.1
    have mem : ∀ z ∈ List.ofFn t, z ∈ A := by
      intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      exact all j
    rw [List.ofFn_succ] at nd last ch mem
    exact ht.2.2 (h _ _ _ nd last mem ch)
  · intro h x y l nd last mem ch
    cases l with
    | nil =>
      have e : x = y := Option.some.inj last
      exact ⟨1, Metric.mem_ball_self (by positivity), (one_smul G x).trans e⟩
    | cons z l =>
      let t : Fin (l.length+2) → X := (x :: z :: l).get
      have eq : List.ofFn t = x :: z :: l := List.ofFn_get _
      have endpt : t (Fin.last (l.length+1)) = y := by
        apply Option.some.inj
        rw [← last_of_tuple, eq, last]
      by_contra hn
      apply h l.length t
      · refine ⟨List.nodup_ofFn.mp (eq.symm ▸ nd), consecutive_iff.mp (eq.symm ▸ ch), ?_⟩
        rw [endpt]
        exact hn
      · exact fun j => mem _ (List.get_mem (x :: z :: l) j)

end InvariantsUniversality.ProductsAndOrbit931
