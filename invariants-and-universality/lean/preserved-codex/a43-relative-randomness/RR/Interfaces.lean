import RR.Statements
import IUYuJumpDock

open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
namespace RR
noncomputable section
open scoped Classical

theorem W_spec (e : ℕ) (x : Tape) (i : ℕ) :
    W e x i = true ↔ ∃ a, Evaluates (tapeNat x) (exprAt e) i a := by
  rw [W, decide_eq_true_eq]

theorem W_index (e : ℕ) (x : Tape) (i : ℕ) :
    W e x i = jumpTape x (stackQuery (Nat.pair e i)) :=
  Bool.eq_iff_iff.mpr ((W_spec _ _ _).trans (jumpTape_index _ _ _).symm)

theorem W_borel (e : ℕ) : Measurable (W e) := by
  apply Measurable.of_eval
  intro i
  simp only [W_index]
  exact (measurable_pi_apply _).comp measurable_jumpTape

theorem W_upper (e : ℕ) (x : Tape) : ActualTuringLe (W e x) (jumpTape x) := by
  have he : tapeNat (W e x) = tapeNat (jumpTape x) ∘ stackQuery ∘ Nat.pair e :=
    funext fun i => congrArg Bool.toNat (W_index _ _ i)
  change ActualTotalRecursiveIn (tapeOracle (jumpTape x)) (tapeNat (W e x))
  rw [he]
  exact .comp (ActualTuringLe.refl _) (.comp (stackQuery_recursive _) (.pair (.const e) .id))

theorem DegreeCE.upper {x y : Tape} (d : DegreeCE x y) : ActualTuringLe y (jumpTape x) := by
  obtain ⟨e,h⟩ := d
  exact ((actualDegree_eq_iff _ _).mp h).2.trans (W_upper _ _)

theorem W_exact (x : Tape) (u : Tape) :
    (∃ e, W e x = u) ↔ ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) g ∧
      ∀ i, u i = true ↔ (g i).Dom := by
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨denote (tapeNat x) (exprAt e), (tape_denotation x _).1, fun i => ?_⟩
    simp only [W_spec, evaluates_denote, Part.dom_iff_mem]
  rintro ⟨g, h, hu⟩
  obtain ⟨e,he⟩ := (tape_evaluator_exact x g).mp h
  refine ⟨e,funext fun i => Bool.eq_iff_iff.mpr ?_⟩
  simp only [W_spec, he, hu, Part.dom_iff_mem]

theorem RandomBelow.mono {x y x' y' : Tape} (h : RandomBelow x y)
    (hx : ActualTuringLe x' x) (hy : ActualTuringLe y y') : RandomBelow x' y' := by
  obtain ⟨r,hr,m⟩ := h
  exact ⟨r,hr.trans hy,fun g a => m g (recursive_oracle_mono hx a)⟩

theorem random_invariant {f : Tape → Tape} (h : Invariant f) {x y : Tape}
    (e : actualDegree x = actualDegree y) (p : RandomBelow x (f x)) :
    RandomBelow y (f y) :=
  p.mono ((actualDegree_eq_iff _ _).mp e).2 ((actualDegree_eq_iff _ _).mp (h _ _ e)).1

theorem random_borel {f : Tape → Tape} (hf : Measurable f) :
    MeasurableSet {x | RandomBelow x (f x)} := by
  let P := {p : Tape × Tape | ActualTuringLe p.2 (f p.1) ∧ MartinLofRelative p.1 p.2}
  have hr : MeasurableSet {p : Tape × Tape | ActualTuringLe p.2 (f p.1)} := by
    simp only [← tape_compiler]
    exact compilesTape_measurable _ _ measurable_snd (hf.comp measurable_fst)
  have hm : MeasurableSet P := hr.inter martinLofRelative_borel
  have hc (w : Tape) : {y | (w,y) ∈ P}.Countable :=
    (actualTapeReducesTo_countable (f w)).mono fun _ hy => hy.1
  obtain ⟨G, hG, hi, _, hu⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections hm hc
  have he : {x | RandomBelow x (f x)} = Prod.fst '' P := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(x,y), hy, rfl⟩
    · rintro ⟨⟨u,y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  rw [he, ← hu, Set.image_iUnion]
  exact MeasurableSet.iUnion fun i => (hG i).image_of_measurable_injOn measurable_fst (hi i)

def Lift (H : ActualDegrees → ActualDegrees) (f : Tape → Tape) :=
  ∀ x, H (actualDegree x) = actualDegree (f x)

def At (H : ActualDegrees → ActualDegrees) (P : Tape → Tape → Prop) (x : Tape) :=
  ∃ y, H (actualDegree x) = actualDegree y ∧ P x y

def BorelDegreeTheorem : Prop :=
  ∀ H : ActualDegrees → ActualDegrees, (∃ f, Measurable f ∧ Lift H f) →
    Cone (At H Strict) → Cone (At H RandomBelow) ∧
    (Cone (At H DegreeCE) → Cone (fun x => H (actualDegree x) = actualDegree (jumpTape x)))

theorem lift_exists {f : Tape → Tape} (hi : Invariant f) : ∃ H, Lift H f :=
  ⟨Quotient.lift (fun x => actualDegree (f x)) (fun x y e => hi x y (Quotient.sound e)),
    fun _ => rfl⟩

theorem Lift.invariant {H : ActualDegrees → ActualDegrees} {f : Tape → Tape}
    (h : Lift H f) : Invariant f := fun x y e => by rw [← h, ← h, e]

theorem quotient_iff : BorelDegreeTheorem ↔ BorelTheorem := by
  have equiv (H : ActualDegrees → ActualDegrees) (f : Tape → Tape) (h : Lift H f) :
      (Cone (At H Strict) → Cone (At H RandomBelow) ∧
        (Cone (At H DegreeCE) → Cone (fun x => H (actualDegree x) = actualDegree (jumpTape x)))) ↔
      (Cone (fun x => Strict x (f x)) → Cone (fun x => RandomBelow x (f x)) ∧
        (Cone (fun x => DegreeCE x (f x)) →
          Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x)))) := by
    have key (P : Tape → Tape → Prop)
        (k : ∀ x y, actualDegree y = actualDegree (f x) → P x y → P x (f x)) :
        At H P = fun x => P x (f x) := by
      funext x
      exact propext ⟨fun ⟨y,e,p⟩ => k x y (e.symm.trans (h x)) p, fun p => ⟨_,h x,p⟩⟩
    have s := key Strict (fun _ _ e p => by
      obtain ⟨u,v⟩ := (actualDegree_eq_iff _ _).mp e
      exact ⟨p.1.trans u,fun w => p.2 (u.trans w)⟩)
    have r := key RandomBelow (fun _ _ e p =>
      p.mono (.refl _) ((actualDegree_eq_iff _ _).mp e).1)
    have c := key DegreeCE (fun _ _ e ⟨i,hi⟩ => ⟨i,hi.trans e⟩)
    unfold Lift at h
    simp only [s,r,c,h]
    exact Iff.rfl
  constructor
  · intro t f hf hi
    obtain ⟨H,h⟩ := lift_exists hi
    exact (equiv H f h).mp (t H ⟨f,hf,h⟩)
  rintro t H ⟨f,hf,h⟩
  exact (equiv H f h).mpr (t f hf h.invariant)

end
end RR
