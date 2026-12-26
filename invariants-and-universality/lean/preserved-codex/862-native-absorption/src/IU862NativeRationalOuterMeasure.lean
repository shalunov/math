import IU862NativeRationalSlack

/-! Countable subadditivity for arbitrary subsets on the actual same
membership model, using coded internal open approximants and explicit
geometric error. The all-subsets output is a genuine outer measure. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 6300

def RosterUnion (M : Model.{u}) (G : M.obj) :=
  collect M fun x => M.mem x (IU882.C M) ∧ ∃ i : N M, M.mem x (read M G i.v)

theorem rosterUnion_spec (G x : M.obj) :
    M.mem x (RosterUnion M G) ↔ M.mem x (IU882.C M) ∧ ∃ i : N M, M.mem x (read M G i.v) := by
  apply collect_spec
  apply sep (IU882.C M)
  apply D.exN
  exact (V.root M).up.mem ((V.const G).rd (Num.norm (V.last (base M))).v)

theorem rosterUnion_open {G : M.obj} (g : ∀ i : N M, ModelOpen M (read M G i.v)) :
    ModelOpen M (RosterUnion M G) := by
  refine ⟨fun x h => ((rosterUnion_spec _ _).mp h).1,?_⟩
  intro x h
  obtain ⟨_,i,ix⟩ := (rosterUnion_spec _ _).mp h
  obtain ⟨n,d⟩ := (g i).2 x ix
  exact ⟨n,fun y p => (rosterUnion_spec _ _).mpr ⟨(C_spec _).mpr ⟨y,rfl⟩,i,d y p⟩⟩

theorem cut_no_larger {L : M.obj} (l : M.mem L (NumberCuts M))
    {q a : QPos M} (no : ¬ cutHas L q) (aL : cutHas L a) : QLt a q := by
  apply (q_trichotomy a q).resolve_right
  rintro (e|e)
  · exact no ((numerical_cut_congr l e).mp aL)
  · exact no (numerical_cut_down l aL e)

theorem cut_slack_not_above {L : M.obj} (l : M.mem L (NumberCuts M))
    {q ε r : QPos M} (no : ¬ cutHas L q) (rr : QLt (qAdd q ε) r) :
    ¬ cutHas (CutAdd M L (RationalCut M ε)) r := by
  intro h
  rcases (cutAdd_has l (rationalCut_mem ε) r).mp h with a|b|⟨s,t,hs,ht,p⟩
  · exact qLt_irrefl _ (qLt_trans (qLt_trans (q_lt_add_left q ε) rr) (cut_no_larger l no a))
  · exact qLt_irrefl _ (qLt_trans (qLt_trans (q_lt_add_right q ε) rr) ((rationalCut_has _ _).mp b))
  · have xl := (q_add_lt_right t).mpr (cut_no_larger l no hs)
    have tl := (q_add_lt_left q).mpr ((rationalCut_has _ _).mp ht)
    exact qLt_irrefl _ (qLt_trans (qLt_trans p (qLt_trans xl tl)) rr)

theorem choose_sum_slack {q r : QPos M} (h : QLt q r) :
    ∃ ε : QPos M, QLt (qAdd q ε) r := by
  let d := qSub r q h
  exact ⟨qHalf d,(qEq_lt_right (qEq_trans (q_add_comm q d) (q_sub_add r q h))).mp
    ((q_add_lt_left q).mpr (q_half_lt d))⟩

theorem numerical_outer_countable_subadd (ad : AD M) {v E G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (s : M.sub E (IU882.C M)) (g : Maps M M.omega (M.power (IU882.C M)) G)
    (cover : ∀ x, M.mem x E → ∃ i : N M, M.mem x (read M G i.v)) :
    M.sub (OuterCandidate M v E) (CountableCutSum M (OuterMassBank M v G)) := by
  intro x hx
  obtain ⟨px,r,pr,xr,all⟩ := (outer_spec _ _ _).mp hx
  let L := CountableCutSum M (OuterMassBank M v G)
  have l := countableCutSum_mem (outerMassBank_maps v G)
  apply Classical.byContradiction
  intro no
  have notq : ¬ cutHas L (qRead M x) := by rwa [cutHas,qCode_read px]
  have rr := (fractionOrder_cmp_read px pr).mp xr
  obtain ⟨ε,aε⟩ := choose_sum_slack rr
  obtain ⟨U,u⟩ := find_openSlack ad w g ε
  have openU (i : N M) := (u i).1.1
  let E' := RosterUnion M U
  have c : OpenAbove M E E' := ⟨rosterUnion_open openU,fun y hy => by
    obtain ⟨i,mem⟩ := cover _ hy
    exact (rosterUnion_spec _ _).mpr ⟨s _ hy,i,(u i).1.2 _ mem⟩⟩
  have cov : ∀ y, M.mem y E' → ∃ i : N M, M.mem y (read M U i.v) :=
    fun y h => ((rosterUnion_spec _ y).mp h).2
  have z := numerical_open_countable_subadd w openU cov r (all E' c)
  have a := openSlack_sum_bound w.1 u r z
  exact cut_slack_not_above l notq aε (by rwa [cutHas,qCode_read pr])

def NumericalOuterMeasure (M : Model.{u}) (o : M.obj) :=
  Maps M (M.power (IU882.C M)) (NumberCuts M) o ∧
  read M o M.empty = M.empty ∧ read M o (IU882.C M) = CutOne M ∧
  (∀ A B, M.sub B (IU882.C M) → M.sub A B → M.sub (read M o A) (read M o B)) ∧
  ∀ E G, M.sub E (IU882.C M) → Maps M M.omega (M.power (IU882.C M)) G →
    (∀ x, M.mem x E → ∃ i : N M, M.mem x (read M G i.v)) →
    M.sub (read M o E) (CountableCutSum M (Values M o G))

theorem outerLaw_roster_values {v G : M.obj}
    (g : Maps M M.omega (M.power (IU882.C M)) G) :
    Values M (OuterLaw M v) G = OuterMassBank M v G := by
  apply graphOn_eq (internal_graph_spec ((V.const (OuterLaw M v)).rd ((V.const G).rd (V.root M))))
    (outerMassBank_graph v G)
  intro i hi
  rw [at_read (outerLaw_graph v) (g.2 _ hi)]

theorem numerical_outer_measure (ad : AD M) {v : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v) :
    NumericalOuterMeasure M (OuterLaw M v) := by
  refine ⟨outerLaw_maps v,?_,?_,?_,?_⟩
  · rw [numerical_outer_extends w (clopen_empty M),w.2.1]
  · rw [numerical_outer_extends w (clopen_full M),w.2.2.1]
  · intro A B b h
    have a : M.sub A (IU882.C M) := fun x y => b _ (h _ y)
    rw [at_read (outerLaw_graph v) ((M.power_spec _ _).mpr a),
      at_read (outerLaw_graph v) ((M.power_spec _ _).mpr b)]
    exact outer_candidate_mono h
  · intro E G e g c
    rw [at_read (outerLaw_graph v) ((M.power_spec _ _).mpr e),outerLaw_roster_values g]
    exact numerical_outer_countable_subadd ad w e g c

theorem actual_outer_product_measure (ad : AD M) {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) :
    NumericalOuterMeasure M (OuterLaw M (ProductClopen M laws)) :=
  numerical_outer_measure ad (numeric_product_content μ)

end IU862.Native.Arithmetic
end
