import FirstJump.Shifted.Game
import RR.Recovery
import IUYuOrbitCover

/-! Adjoining a fair tape. The parameter supplied by A.4.3 need not be total.
All uses of Turing join below have graph targets. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 1400

open InvariantsUniversality.Chapter8.MissingMass
  (split split_fair_independent split_continuous join_split rawTapeDet_aemeasurable)
open RR.Cube

theorem join_fair : MeasurePreserving join (fairHaar.prod fairHaar) fairHaar := by
  refine ⟨join_continuous.measurable,?_⟩
  have e : fairHaar.map split = fairHaar.prod fairHaar := split_fair_independent
  rw [← e,Measure.map_map join_continuous.measurable split_continuous.measurable,
    show join ∘ split = id from funext join_split, Measure.map_id]

theorem join_congr {x y r s : Tape} (h : actualDegree x = actualDegree y)
    (e : actualDegree r = actualDegree s) :
    actualDegree (join (x,r)) = actualDegree (join (y,s)) := by
  obtain ⟨a,b⟩ := (actualDegree_eq_iff _ _).mp h
  obtain ⟨c,d⟩ := (actualDegree_eq_iff _ _).mp e
  exact (actualDegree_eq_iff _ _).mpr ⟨join_mono a c,join_mono b d⟩

/-- A Borel version on the chosen law that still respects every degree.
Use the published countable Borel orbit cover and move to the first
good representative. On orbits missing the good set use the identity. -/
theorem invariant_version {f : Tape → Tape} (hi : Invariant f)
    (μ : Measure Tape) (hf : AEMeasurable f μ) :
    ∃ g, Measurable g ∧ Invariant g ∧ f =ᵐ[μ] g := by
  obtain ⟨N, bad, mN, nN⟩ := exists_measurable_superset_of_null (ae_iff.mp hf.ae_eq_mk)
  let V := hf.mk f
  have eq (x : Tape) (hx : x ∉ N) : f x = V x := by
    by_contra hn
    exact hx (bad hn)
  let E := fun x y : Tape => actualDegree x = actualDegree y
  have e : Equivalence E := ⟨fun _ => rfl, fun h => Eq.symm h, fun a b => Eq.trans a b⟩
  have m : MeasurableSet {p : Tape × Tape | E p.1 p.2} := degree_borel measurable_fst measurable_snd
  have c (x) : {y | E x y}.Countable := (actualTapeReducesTo_countable x).mono
    fun _ he => ((actualDegree_eq_iff _ _).mp he).2
  obtain ⟨T, hT, _, cover⟩ := borelInvolutions e m c
  let A : Set Tape := {x | ∃ i, T i x ∉ N}
  have ma : MeasurableSet A := by
    simp only [A,Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => mN.compl.preimage (hT i)
  have sat (x y : Tape) (h : E x y) (hx : x ∈ A) : y ∈ A := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨k,hk⟩ := (cover y (T i x)).mp
      (e.trans (e.symm h) ((cover x _).mpr ⟨i,rfl⟩))
    exact ⟨k,by rwa [hk]⟩
  have good (x : Tape) (hx : x ∉ N) : x ∈ A := by
    obtain ⟨k,hk⟩ := (cover x x).mp (e.refl x)
    exact ⟨k,by rwa [hk]⟩
  let p : ℕ → Tape → Prop := fun i x => T i x ∉ N ∨ x ∉ A
  have mp (i) : MeasurableSet {x | p i x} := (mN.compl.preimage (hT i)).union ma.compl
  have hp (x) : ∃ i, p i x := by
    by_cases h : x ∈ A
    · obtain ⟨i,u⟩ := h
      exact ⟨i,.inl u⟩
    exact ⟨0,.inr h⟩
  let w := fun x => T (Nat.find (hp x)) x
  have mw : Measurable w := Measurable.find hT mp hp
  let g := N.piecewise (A.piecewise (V ∘ w) id) V
  have mg : Measurable g := Measurable.piecewise mN
    (Measurable.piecewise ma (hf.measurable_mk.comp mw) measurable_id) hf.measurable_mk
  have inside (x) (hx : x ∈ A) : actualDegree (g x) = actualDegree (f x) := by
    by_cases hn : x ∈ N
    · have hw : w x ∉ N := (Nat.find_spec (hp x)).resolve_right (not_not.mpr hx)
      simp only [g,Set.piecewise_eq_of_mem N _ _ hn,Set.piecewise_eq_of_mem A _ _ hx,
        Function.comp_apply, ← eq _ hw]
      exact hi _ _ ((cover x (w x)).mpr ⟨_,rfl⟩).symm
    simp only [g,Set.piecewise_eq_of_notMem N _ _ hn,eq x hn]
  have outside (x) (hx : x ∉ A) : g x = x := by
    have hn := not_not.mp (mt (good x) hx)
    simp [g,hn,hx]
  refine ⟨g,mg,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ A
    · exact (inside x hx).trans ((hi x y h).trans (inside y (sat x y h hx)).symm)
    rw [outside x hx,outside y (mt (sat y x h.symm) hx),h]
  have u : ∀ᵐ x ∂μ, x ∉ N := ae_iff.mpr (by simpa using nN)
  filter_upwards [u] with x hx
  simpa only [g,Set.piecewise_eq_of_notMem N _ _ hx] using eq x hx

def Adjoins (f : Tape → Tape) (y : Tape) :=
  ∀ᵐ s ∂fairHaar, actualDegree (f (join (y,s))) = actualDegree (join (f y,s))

theorem adjoins_invariant {f : Tape → Tape} (hi : Invariant f)
    {x y : Tape} (e : actualDegree x = actualDegree y) (h : Adjoins f x) : Adjoins f y := by
  unfold Adjoins at *
  filter_upwards [h] with s hs
  exact (hi _ _ (join_congr e.symm rfl)).trans (hs.trans (join_congr (hi _ _ e) rfl))

theorem ae_borel {α : Type} [MeasurableSpace α] {P : α → Tape → Prop}
    (h : MeasurableSet {p : α × Tape | P p.1 p.2}) :
    MeasurableSet {x | ∀ᵐ y ∂fairHaar, P x y} := by
  let C : Set (α × Tape) := {p | P p.1 p.2}ᶜ
  have sc (x : α) : Prod.mk x ⁻¹' C = {y | ¬ P x y} := by
    ext z
    rfl
  have e : {x | ∀ᵐ y ∂fairHaar, P x y} =
      {x | fairHaar (Prod.mk x ⁻¹' C) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,sc,ae_iff]
  rw [e]
  have m := measurable_measure_prodMk_left (ν:=fairHaar) (s:=C) h.compl
  exact measurableSet_eq_fun m (measurable_const (a:=(0:ℝ≥0∞)))

theorem adjoins_borel {f : Tape → Tape} (hf : Measurable f) :
    MeasurableSet {y | Adjoins f y} :=
  ae_borel (degree_borel (hf.comp join_continuous.measurable)
    (join_continuous.measurable.comp ((hf.comp measurable_fst).prodMk measurable_snd)))

private def basePoint (b : Tape) : Point := fun i =>
  ⟨((b i).toNat : ℝ), by cases b i <;> norm_num⟩

private theorem base_read (b : Tape) : Reduces (graph b) (cuts (basePoint b)) := by
  let P (X : Record) (k : ℕ) :=
    (k.unpair.2 = 0 ∧ code k.unpair.1 2 1 0 1 ∈ X) ∨
    (k.unpair.2 = 1 ∧ code k.unpair.1 2 1 0 0 ∈ X)
  have read (j : ℕ) : Num (fun k => code k.unpair.1 2 1 0 j) := fun _ =>
    .pair .left (.pair (.const 2) (.pair (.const 1) (.pair (.const 0) (.const j))))
  have test : Test P :=
    ((test_check fun _ => Check.eq .right (.const 0)).and (test_mem (read 1))).or
    ((test_check fun _ => Check.eq .right (.const 1)).and (test_mem (read 0)))
  refine ⟨_,test,?_⟩
  ext k
  simp only [Set.mem_ofPred_eq,P,bound_low,bound_high,basePoint,graph,tapeNat]
  cases b k.unpair.1 <;> norm_num

private theorem col_shift {E : Record} {r s x y : Tape}
    (h : Reduces (graph x) (columns E (graph r)) ∧
      Reduces (columns E (graph r)) (graph x))
    (k : Reduces (graph y) (columns E (graph (join (r,s)))) ∧
      Reduces (columns E (graph (join (r,s)))) (graph y)) :
    actualDegree y = actualDegree (join (x,s)) := by
  have a : Reduces E (graph x) := (col_left _ _).trans h.2
  have b : ActualTuringLe r x := (graph_iff _ _).mp ((col_right _ _).trans h.2)
  have c : Reduces E (graph y) := (col_left _ _).trans k.2
  have d : ActualTuringLe (join (r,s)) y := (graph_iff _ _).mp ((col_right _ _).trans k.2)
  have u : ActualTuringLe r y := ActualTuringLe.trans (join_projects _ _).1 d
  have v : ActualTuringLe s y := ActualTuringLe.trans (join_projects _ _).2 d
  exact (actualDegree_eq_iff _ _).mpr
    ⟨(graph_iff _ _).mp (k.1.trans (col_pair
      (a.trans ((graph_iff _ _).mpr (join_projects _ _).1))
      ((graph_iff _ _).mpr (join_mono b (ActualTuringLe.refl _))))),
    join_upper ((graph_iff _ _).mp (h.1.trans (col_pair c ((graph_iff _ _).mpr u)))) v⟩

theorem adjoin_cofinal {f : Tape → Tape} (hi : Invariant f)
    (hs : Cone (fun x => Strict x (f x)))
    (meas : ∀ μ : Measure Tape, IsFiniteMeasure μ → AEMeasurable f μ) :
    Cofinal (Adjoins f) := by
  intro b
  obtain ⟨d,hd⟩ := hs
  obtain ⟨u,hb,ht⟩ := tape_cones_meet b d
  let a := basePoint u
  have above (r : Tape) : ActualTuringLe u (name a r) := (graph_iff _ _).mp
    ((base_read u).trans ((col_left _ _).trans (RR.Cube.reverse _ _)))
  obtain ⟨g,hg,ig,v⟩ := invariant_version hi (fairHaar.map (name a)) (meas _ inferInstance)
  have e : ∀ᵐ r ∂fairHaar, f (name a r) = g (name a r) :=
    ae_of_ae_map (name_measurable a).aemeasurable v
  have h : ∀ᵐ r ∂fairHaar, Strict (name a r) (g (name a r)) := by
    filter_upwards [e] with r hr
    rw [← hr]
    exact hd _ (ActualTuringLe.trans ht (above r))
  obtain ⟨E,_,he,_⟩ := RR.Slice.fixed_parameter a hg ig h
  let P := fun r => (Reduces (graph (name a r)) (columns (cuts a) (graph r)) ∧
      Reduces (columns (cuts a) (graph r)) (graph (name a r))) ∧
    (Reduces (graph (f (name a r))) (columns E (graph r)) ∧
      Reduces (columns E (graph r)) (graph (f (name a r))))
  have all : ∀ᵐ r ∂fairHaar, P r := by
    filter_upwards [(fixed_name a).2,he,e] with r t w q
    exact ⟨t,by rw [q]; exact w⟩
  have pair : ∀ᵐ z ∂fairHaar.prod fairHaar, P (join z) :=
    join_fair.quasiMeasurePreserving.ae all
  obtain ⟨r,hr,hr'⟩ := (all.and (Measure.ae_ae_of_ae_prod pair)).exists
  refine ⟨name a r, ActualTuringLe.trans hb (above r), ?_⟩
  unfold Adjoins
  filter_upwards [hr'] with s t
  exact (hi _ _ (col_shift hr.1 t.1).symm).trans (col_shift hr.2 t.2)

theorem adjoin_borel {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (hs : Cone (fun x => Strict x (f x))) : Cone (Adjoins f) :=
  RR.cone_of_cofinal (adjoins_borel hf) (fun e => adjoins_invariant hi e)
    (adjoin_cofinal hi hs (fun _ _ => hf.aemeasurable))

theorem adjoin_ad (ad : NaturalAD) {f : Tape → Tape} (hi : Invariant f)
    (hs : Cone (fun x => Strict x (f x))) : Cone (Adjoins f) :=
  cone_of_cofinal_ad ad (fun e => adjoins_invariant hi e)
    (adjoin_cofinal hi hs (fun μ _h => rawTapeDet_aemeasurable (rawTapeDeterminacy_of_naturalAD ad) μ f))

end
end FirstJump.Shifted
