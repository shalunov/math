import FirstJump.Shifted.Condition
import FirstJump.Shifted.Decode

/-! Cofinal selection for every closed set with nonempty sections, including
the set of parameters supporting the majorants. -/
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
open InvariantsUniversality.Chapter8.MissingMass (split_continuous)

def Eligible (L : Set (Tape × Point)) (a j : ℕ) (C : Word) (y r : Tape) :=
  Names (parameter y) (desc y) ∧ (base y,parameter y) ∈ L ∧
    ConditionP (base y) (parameter y) (shift y) r a j C

theorem eligible_borel {L : Set (Tape × Point)} (u : IsClosed L)
    {f : Tape → Tape} (hf : Measurable f) (a j : ℕ) (C : Word) :
    MeasurableSet {y | Eligible L a j C y (f y)} := by
  have b : Measurable base := split_continuous.fst.measurable
  have d : Measurable desc := split_continuous.snd.measurable
  have p : Measurable parameter := decode_borel.comp d
  have t : Measurable shift := split_continuous.fst.measurable.comp d
  have n : IsClosed {z : Point × Tape | Names z.1 z.2} := names_closed continuous_fst continuous_snd
  exact (n.measurableSet.preimage (p.prodMk d)).inter
    ((u.measurableSet.preimage (b.prodMk p)).inter (condition_borel a j C b p t hf))

theorem eligible_cofinal {L : Set (Tape × Point)} (l : ∀ b, ∃ p, (b,p) ∈ L)
    {f : Tape → Tape} (s : Cone (Sufficient f)) :
    ∃ a j C, Cofinal (fun y => Eligible L a j C y (f y)) := by
  obtain ⟨d,u⟩ := s
  have h : Cofinal (fun y => ∃ i : ℕ × ℕ × Word, Eligible L i.1 i.2.1 i.2.2 y (f y)) := by
    intro e
    obtain ⟨b,hb,le⟩ := tape_cones_meet d e
    obtain ⟨p,hp⟩ := l b
    obtain ⟨t,ht⟩ := (u b hb p).exists
    obtain ⟨a,j,C,w⟩ := ht (f (Y b p t)) rfl
    refine ⟨Y b p t,ActualTuringLe.trans le (Y_above _ _ _),(a,j,C),?_⟩
    simp only [Eligible,parameter_Y,desc_Y,base_Y,shift_Y]
    exact ⟨nameTape_correct p t,hp,w⟩
  obtain ⟨⟨a,j,C⟩,v⟩ := cofinal_countable
    (P:=fun i : ℕ × ℕ × Word => fun y => Eligible L i.1 i.2.1 i.2.2 y (f y)) h
  exact ⟨a,j,C,v⟩

/-- All geometric and randomness conclusions, independent of how the output
representatives are supplied. The parameter map lands continuously in L. -/
structure Family (L : Set (Tape × Point)) (y : Tape → Tape) : Prop where
  continuous_y : Continuous y
  above : ∀ v, ActualTuringLe v (y v)
  equivalent : Cone (fun v => actualDegree v = actualDegree (y v))
  valid : ∀ v, Names (parameter (y v)) (desc (y v))
  member : ∀ v, (base (y v),parameter (y v)) ∈ L
  exact_y : ∀ v, Y (base (y v)) (parameter (y v)) (shift (y v)) = y v
  continuous_base : Continuous (fun v => base (y v))
  continuous_parameter : Continuous (fun v => parameter (y v))
  closed : IsClosed {z : Tape × Tape | z.2 ∈ K (base (y z.1)) (parameter (y z.1))}
  measurable : Measurable (fun v => minimum (base (y v)) (parameter (y v)))
  least : ∀ v, Least (K (base (y v)) (parameter (y v))) (minimum (base (y v)) (parameter (y v)))
  random : ∀ v, MartinLofRelative v (minimum (base (y v)) (parameter (y v)))

theorem family_of_selection {L : Set (Tape × Point)} {a j : ℕ} {C : Word} {y : Tape → Tape}
    {P : Tape → Prop} (s : Selected P y) (h : ∀ x, P x → ∃ r, Eligible L a j C x r) :
    Family L y := by
  have q (v) := h _ (s.2.1 v).1
  have n (v) : Names (parameter (y v)) (desc (y v)) := (q v).choose_spec.1
  have e (v) := rebuild (n v) (q v).choose_spec.2.2.1
  have b : Continuous (fun v => base (y v)) := split_continuous.fst.comp s.1
  have p : Continuous (fun v => parameter (y v)) :=
    continuous_decode (c:=fun v => desc (y v)) (split_continuous.snd.comp s.1) n
  refine ⟨s.1,fun v => (s.2.1 v).2,s.2.2,n,fun v => (q v).choose_spec.2.1,e,b,p,
    closed_K (b.comp continuous_fst) (p.comp continuous_fst) continuous_snd,
    minimum_borel.comp (b.measurable.prodMk p.measurable),fun _ => minimum_spec _ _,?_⟩
  intro v
  have r := (q v).choose_spec.2.2.2.1
  rw [e v] at r
  exact fun g hg => r g (recursive_oracle_mono (s.2.1 v).2 hg)

theorem Family.continuous_into {L : Set (Tape × Point)} {y : Tape → Tape} (h : Family L y) :
    Continuous (fun v => (⟨(base (y v),parameter (y v)),h.member v⟩ : L)) :=
  (h.continuous_base.prodMk h.continuous_parameter).subtype_mk _

theorem selection_borel {L : Set (Tape × Point)} (u : IsClosed L) (l : ∀ b, ∃ p, (b,p) ∈ L)
    {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (low : Cone (fun x => ActualTuringLe x (f x))) (h : Cofinal (EveryMinimum f)) :
    ∃ a j C y, Family L y ∧ ∀ v, ConditionP (base (y v)) (parameter (y v))
      (shift (y v)) (f (y v)) a j C := by
  have e : Cone (EveryMinimum f) := RR.cone_of_cofinal (everyMinimum_borel hf)
    (fun d => everyMinimum_invariant hi d) h
  have g := adjoin_borel hf hi (everyMinimum_strict e low)
  obtain ⟨a,j,C,k⟩ := eligible_cofinal l (condition_ae (.inr hf) hi e g)
  obtain ⟨y,q⟩ := select_borel (eligible_borel u hf a j C) k
  exact ⟨a,j,C,y,family_of_selection q (fun x d => ⟨f x,d⟩),fun v => (q.2.1 v).1.2.2⟩

theorem selection_ad (ad : NaturalAD) {L : Set (Tape × Point)} (l : ∀ b, ∃ p, (b,p) ∈ L)
    {f : Tape → Tape} (hi : Invariant f)
    (low : Cone (fun x => ActualTuringLe x (f x))) (h : Cofinal (EveryMinimum f)) :
    ∃ a j C y, Family L y ∧ ∀ v, ∃ r, actualDegree r = actualDegree (f (y v)) ∧
      ConditionP (base (y v)) (parameter (y v)) (shift (y v)) r a j C := by
  have e : Cone (EveryMinimum f) := cone_of_cofinal_ad ad
    (fun d => everyMinimum_invariant hi d) h
  have g := adjoin_ad ad hi (everyMinimum_strict e low)
  obtain ⟨a,j,C,k⟩ := eligible_cofinal l (condition_ae (.inl ad) hi e g)
  let P (x : Tape) := ∃ r, actualDegree r = actualDegree (f x) ∧ Eligible L a j C x r
  have c : Cofinal P := by
    intro b
    obtain ⟨x,le,w⟩ := k b
    exact ⟨x,le,f x,rfl,w⟩
  obtain ⟨y,q⟩ := select_ad ad c
  refine ⟨a,j,C,y,family_of_selection (a:=a) (j:=j) (C:=C) q ?_,?_⟩
  · rintro _ ⟨r,_,d⟩
    exact ⟨r,d⟩
  intro v
  obtain ⟨r,w,d⟩ := (q.2.1 v).1
  exact ⟨r,w,d.2.2⟩

end
end FirstJump.Shifted
