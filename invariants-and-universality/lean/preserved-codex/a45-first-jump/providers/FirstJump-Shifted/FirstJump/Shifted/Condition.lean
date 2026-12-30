import FirstJump.Shifted.Density
import FirstJump.Shifted.Rows

/-! Fubini for joined presentations and the simultaneous condition on a cylinder. -/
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
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open InvariantsUniversality.InvariantChoice.FiniteHead (actualPairEvent_ae_prod_iff)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word rawCylinder)

theorem flip_ae {R : Tape → Tape → Prop}
    (h : NaturalAD ∨ MeasurableSet {z : Tape × Tape | R z.1 z.2})
    (q : ∀ᵐ s ∂fairHaar, ∀ᵐ t ∂fairHaar, R s t) :
    ∀ᵐ t ∂fairHaar, ∀ᵐ s ∂fairHaar, R s t := by
  rcases h with ad | m
  · obtain ⟨det,games⟩ := chapter8_game_instances_of_naturalAD ad
    have k := (actualPairEvent_ae_prod_iff det games {z | R z.1 z.2}).mpr q
    exact Measure.ae_ae_of_ae_prod (p:=fun z => R z.2 z.1)
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae k)
  exact (Measure.ae_ae_comm (p:=R) m).mp q

theorem shift_ae {f : Tape → Tape} (reg : NaturalAD ∨ Measurable f) (hi : Invariant f)
    (b : Tape) (p : Point) (h : ∀ t, Adjoins f (Y b p t)) :
    ∀ᵐ t ∂fairHaar, ∀ᵐ s ∂fairHaar,
      actualDegree (join (f (Y b p s),t)) = actualDegree (join (f (Y b p t),s)) := by
  let R (s t : Tape) := actualDegree (f (join (Y b p s,t))) = actualDegree (join (f (Y b p s),t))
  have m : NaturalAD ∨ MeasurableSet {z : Tape × Tape | R z.1 z.2} := by
    rcases reg with ad | hf
    · exact .inl ad
    have u : Measurable (fun z : Tape × Tape => Y b p z.1) :=
      Y_borel measurable_const measurable_const measurable_fst
    exact .inr (degree_borel (hf.comp (join_continuous.measurable.comp (u.prodMk measurable_snd)))
      (join_continuous.measurable.comp ((hf.comp u).prodMk measurable_snd)))
  have v := flip_ae (R:=R) m (Filter.Eventually.of_forall h)
  filter_upwards [v,regular_ae p] with t vt ht
  filter_upwards [vt,h t,regular_ae p] with s vs w hs
  exact (vs.symm.trans (hi _ _ (joined_shift hs ht))).trans w

def GoodRows (b : Tape) (p : Point) (r : Tape) (a j : ℕ) (s : Tape) :=
  Regular p s ∧ Rows a j (join (r,s)) (join (Y b p s,minimum b p)) (minimum b p)

def ConditionP (b : Tape) (p : Point) (t r : Tape) (a j : ℕ) (C : Word) :=
  Regular p t ∧ MartinLofRelative (Y b p t) (minimum b p) ∧
    High C {s | GoodRows b p r a j s}

theorem goodRows_borel {α : Type} [MeasurableSpace α] {b : α → Tape} {p : α → Point}
    {r s : α → Tape} (a j : ℕ) (hb : Measurable b) (hp : Measurable p)
    (hr : Measurable r) (hs : Measurable s) :
    MeasurableSet {x | GoodRows (b x) (p x) (r x) a j (s x)} := by
  have m := minimum_borel.comp (hb.prodMk hp)
  exact (regular_borel hp hs).inter (rows_borel a j
    (join_continuous.measurable.comp (hr.prodMk hs))
    (join_continuous.measurable.comp ((Y_borel hb hp hs).prodMk m)) m)

theorem condition_borel {α : Type} [MeasurableSpace α] {b : α → Tape} {p : α → Point}
    {t r : α → Tape} (a j : ℕ) (C : Word) (hb : Measurable b) (hp : Measurable p)
    (ht : Measurable t) (hr : Measurable r) :
    MeasurableSet {x | ConditionP (b x) (p x) (t x) (r x) a j C} := by
  let S : Set (α × Tape) := {z | z.2 ∈ rawCylinder C ∧ GoodRows (b z.1) (p z.1) (r z.1) a j z.2}
  have u : MeasurableSet S := ((rawCylinder_open C).measurableSet.preimage measurable_snd).inter
    (goodRows_borel a j (hb.comp measurable_fst) (hp.comp measurable_fst)
      (hr.comp measurable_fst) measurable_snd)
  have m := minimum_borel.comp (hb.prodMk hp)
  have v (x) : rawCylinder C ∩ {s | GoodRows (b x) (p x) (r x) a j s} =
      Prod.mk x ⁻¹' S := by ext; rfl
  refine (regular_borel hp ht).inter ((martinLofRelative_borel.preimage
    ((Y_borel hb hp ht).prodMk m)).inter ?_)
  change MeasurableSet {x | High C {s | GoodRows (b x) (p x) (r x) a j s}}
  simp only [High,Measure.real,v]
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν:=fairHaar) u).ennreal_toReal

def Sufficient (f : Tape → Tape) (b : Tape) :=
  ∀ p, ∀ᵐ t ∂fairHaar, ∀ r, actualDegree r = actualDegree (f (Y b p t)) →
    ∃ a j C, ConditionP b p t r a j C

theorem condition_ae {f : Tape → Tape} (reg : NaturalAD ∨ Measurable f) (hi : Invariant f)
    (h : Cone (EveryMinimum f)) (g : Cone (Adjoins f)) : Cone (Sufficient f) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := g
  obtain ⟨b₀,u,v⟩ := tape_cones_meet d e
  refine ⟨b₀,fun b hb p => ?_⟩
  have above (s) := ActualTuringLe.trans hb (Y_above b p s)
  have shift := shift_ae reg hi b p fun s => he _ (ActualTuringLe.trans v (above s))
  filter_upwards [common_minimum b p,shift] with t ht w
  intro r hr
  have q : ∀ᵐ s ∂fairHaar, ∃ i : ℕ × ℕ, GoodRows b p r i.1 i.2 s := by
    filter_upwards [common_minimum b p,w] with s hs eq
    have z : actualDegree (join (f (Y b p s),t)) = actualDegree (join (r,s)) :=
      eq.trans (join_congr hr.symm rfl)
    have le := ActualTuringLe.trans (join_projects _ _).1 ((actualDegree_eq_iff _ _).mp z).1
    obtain ⟨a,j,w'⟩ := (hd _ (ActualTuringLe.trans u (above s)) _ hs.2).mono le (ActualTuringLe.refl _)
    exact ⟨(a,j),hs.1,w'⟩
  obtain ⟨⟨a,j⟩,C,k⟩ := countable_density (P:=fun i : ℕ × ℕ => GoodRows b p r i.1 i.2)
    (fun i => goodRows_borel i.1 i.2 measurable_const measurable_const measurable_const measurable_id) q
  exact ⟨a,j,C,ht.1,ht.2.1,k⟩

end
end FirstJump.Shifted
