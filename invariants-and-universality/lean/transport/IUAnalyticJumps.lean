import IUAnalyticQuotas
import IUChapter4ClosedOrdinalCorollariesStock

open Set MeasureTheory
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Chapter1.Common

namespace InvariantsUniversality.AnalyticQuotas
noncomputable section
universe d i x y z o

variable {I : Type i} [Countable I] [Nonempty I] {Y : I → Type y}
  [∀ j, MeasurableSpace (Y j)] [∀ j, StandardBorelSpace (Y j)]
  (H : ∀ j, Setoid (Y j))

theorem analytic_joint (hH : ∀ j, AnalyticBorelGraph (H j).r) :
    AnalyticBorelGraph (joint H) := by
  let := upgradeStandardBorel (∀ j, Y j)
  let S (j : I) := {p : (∀ j, Y j) × (∀ j, Y j) | H j (p.1 j) (p.2 j)}
  have e : {p : (∀ j, Y j) × (∀ j, Y j) | joint H p.1 p.2} = ⋂ j, S j := by
    ext p
    simp only [joint,S,mem_ofPred_eq,mem_iInter]
  unfold AnalyticBorelGraph
  dsimp only
  rw [e]
  apply AnalyticSet.iInter
  intro j
  let := upgradeStandardBorel (Y j)
  have hm : Measurable (fun p : (∀ j, Y j) × (∀ j, Y j) => (p.1 j,p.2 j)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  exact Chapter1.analytic_preimage_measurable (hH j) hm

variable {W : Type y} [MeasurableSpace W] {R : Chapter1.Relation W}

theorem transport {A B A' B' : Code}
    (fromA : Reduces A A') (toB : Reduces B' B)
    (h : AllHomomorphismsForce A.rel R B.rel) :
    AllHomomorphismsForce A'.rel R B'.rel := by
  obtain ⟨u,hu,eu⟩ := fromA
  obtain ⟨v,hv,ev⟩ := toB
  intro f hf
  obtain ⟨a,g,hg,eg⟩ := h (f ∘ u)
    ⟨hf.1.comp hu,fun s t e => hf.2 _ _ ((eu s t).mp e)⟩
  have he (t : B'.carrier) : R (f (u a)) (f (u (g (v t)).val)) := (g (v t)).property
  exact ⟨u a,fun t => ⟨_,he t⟩,(hu.comp (measurable_subtype_coe.comp (hg.comp hv))).subtype_mk,
    fun s t => (ev s t).trans ((eg (v s) (v t)).trans (eu _ _))⟩

theorem ladders {a b : Ordinal.{o}} (c : Countable (Iio a)) (hb : 0 < b) (h : b ≤ a)
    (M N : LadderSystem.{o}) :
    (AllHomomorphismsForce (FS M a).rel R (FS M b).rel ↔
      AllHomomorphismsForce (FS N a).rel R (FS N b).rel) ∧
    (Chapter1.Reduces (FS M (badCutThreshold a b)).rel R ↔
      Chapter1.Reduces (FS N (badCutThreshold a b)).rel R) := by
  have cb := countableOrdinalDown c h
  have ct := countableOrdinalDown c (badCutThreshold_mem hb).1
  exact ⟨⟨transport (fsChangeLadders M N a c) (fsChangeLadders N M b cb),
    transport (fsChangeLadders N M a c) (fsChangeLadders M N b cb)⟩,
    ⟨fun r => Chapter1.Reduces.trans (fsChangeLadders N M _ ct) r,
     fun r => Chapter1.Reduces.trans (fsChangeLadders M N _ ct) r⟩⟩

theorem above_eq (M : LadderSystem.{o}) {b : Ordinal.{o}}
    (cb : Countable (Iio b)) (hb : 0 < b) :
    ¬ Chapter1.Reduces (FS M (badCutThreshold b b)).rel (@Eq (ℕ → Bool)) := by
  intro h
  apply Chapter4.VirtualBaire.fs_strict_of_lt M
    (countableOrdinalDown cb (badCutThreshold_mem hb).1) (badCutThreshold_pos hb le_rfl)
  rw [fs_zero]
  exact h

theorem jump_test [StandardBorelSpace W] [Nonempty W]
    (hR : Equivalence R) (haR : AnalyticBorelGraph R)
    (M : LadderSystem.{o}) {a b : Ordinal.{o}} (c : Countable (Iio a))
    (hb : 0 < b) (h : b ≤ a) :
    AllHomomorphismsForce (FS M a).rel R (FS M b).rel ↔
      ¬ Chapter1.Reduces (FS M (badCutThreshold a b)).rel R := by
  let N := instantiatedPrintedIntervalTheorem a c
  have T : PrintedAllTargetAndFiberTests.{o,y,0} N R :=
    printed_all_target_and_fiber_tests_4_3_1 N R c (hb.trans_le h) hR haR
  obtain ⟨p,q⟩ := ladders (R := R) c hb h M N.L
  exact p.trans ((T.2.2.2 b hb h).trans (not_congr q.symm))

theorem jump_prime (M : LadderSystem.{o}) {b : Ordinal.{o}}
    (cb : Countable (Iio b)) (hb : 0 < b) : PrimeToEquality (FS M b).rel := by
  have ha : AnalyticBorelGraph (@Eq (ℕ → Bool)) :=
    measurable_analyticBorelGraph (measurableSet_eq_fun measurable_fst measurable_snd)
  have F := (jump_test ⟨Eq.refl,Eq.symm,Eq.trans⟩ ha M cb hb le_rfl).mpr (above_eq M cb hb)
  intro f hf hi
  obtain ⟨a,g,hg,he⟩ := F f ⟨hf,hi⟩
  have e (t) : f a = f (g t).val := (g t).property
  exact ⟨fun t => (g t).val,⟨measurable_subtype_coe.comp hg,he⟩,
    fun t s => (e t).symm.trans (e s)⟩

abbrev J (M : LadderSystem.{o}) (a : Ordinal.{o}) : Setoid (FS M a).carrier :=
  ⟨(FS M a).rel,(FS M a).equiv⟩

omit [Countable I] [Nonempty I] [∀ j, StandardBorelSpace (Y j)] in
theorem hom_iff {X : Type x} [MeasurableSpace X] (P : Setoid X) (f : X → ∀ j, Y j) :
    Homomorphism P.r (joint H) f ↔
    BorelHomFamily Y P.r (fun j => (H j).r) (fun j t => f t j) :=
  ⟨fun h j => ⟨(measurable_pi_apply j).comp h.1,fun t s e => h.2 t s e j⟩,
   fun h => ⟨measurable_pi_iff.mpr fun j => (h j).1,fun t s e j => (h j).2 t s e⟩⟩

theorem geo_13_1_2 [∀ j, Nonempty (Y j)] (hH : ∀ j, AnalyticBorelGraph (H j).r) :
    (∀ {X : Type x} {Z : Type z} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
      [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
      (P : Setoid X) (L : Setoid Z),
      MeasurableSet {p : X × X | P p.1 p.2} → MeasurableSet {p : Z × Z | L p.1 p.2} →
      PrimeToEquality L.r →
      (AllSystems.{d} P L H ↔
        AllHomomorphismsForce P.r (ProductComparator (fun j => (H j).r)) L.r)) ∧
    ∀ (M : LadderSystem.{o}) (a b : Ordinal.{o}), Countable (Iio a) → 0 < b → b ≤ a →
      let _ : StandardBorelSpace (FS M a).carrier := fsStandard M a
      (AllSystems.{d} (J M a) (J M b) H ↔
        ¬ Chapter1.Reduces (J M (badCutThreshold a b)).r
          (ProductComparator (fun j => (H j).r))) := by
  constructor
  · intro X Z _ _ _ _ _ _ P L _ hL hp
    exact ⟨force P L H hH,solve P L H hL hp⟩
  · intro M a b c hb h
    let _ : StandardBorelSpace (FS M a).carrier := fsStandard M a
    let _ : StandardBorelSpace (FS M b).carrier := fsStandard M b
    let _ : Nonempty (FS M a).carrier := ⟨(FS M a).point⟩
    let _ : Nonempty (FS M b).carrier := ⟨(FS M b).point⟩
    have hp := jump_prime M (countableOrdinalDown c h) hb
    have he : Equivalence (joint H) :=
      ⟨fun _ j => (H j).refl _,fun e j => (H j).symm (e j),
       fun e f j => (H j).trans (e j) (f j)⟩
    exact Iff.trans ⟨force (J M a) (J M b) H hH,solve (J M a) (J M b) H (fsBorel M b) hp⟩
      (jump_test he (analytic_joint H hH) M c hb h)

end
end InvariantsUniversality.AnalyticQuotas
