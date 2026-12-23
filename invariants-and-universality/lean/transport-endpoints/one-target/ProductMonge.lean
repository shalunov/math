module
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Probability.UniformOn
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sum
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith

public import ConditionalRead
import all ConditionalRead

public section

open scoped Classical ENNReal Topology MeasureTheory
open MeasureTheory Set Filter Function ProbabilityTheory

public section
open scoped Classical
open MeasureTheory Set Function
namespace InvariantsUniversality.Transport.ProductMonge
variable {X : ℕ → Type*}
abbrev Other (i : ℕ) (X : ℕ → Type*) := (j : {n : ℕ // n ≠ i}) → X j.1

def joinAt (i : ℕ) (w : X i × Other i X) (j : ℕ) : X j :=
  if h : j = i then h.symm ▸ w.1 else w.2 ⟨j,h⟩

def splitAt (i : ℕ) (x : (j : ℕ) → X j) : X i × Other i X :=
  (x i, fun j => x j.1)

@[simp] theorem joinAt_self (i : ℕ) (w : X i × Other i X) :
    joinAt i w i = w.1 := by simp [joinAt]

theorem joinAt_other (i j : ℕ) (w : X i × Other i X) (h : j ≠ i) :
    joinAt i w j = w.2 ⟨j,h⟩ := by simp [joinAt,h]

@[simp] theorem splitAt_joinAt (i : ℕ) (w : X i × Other i X) :
    splitAt i (joinAt i w) = w := by
  apply Prod.ext
  · exact joinAt_self i w
  · funext j
    exact joinAt_other i j.1 w j.2

@[simp] theorem joinAt_splitAt (i : ℕ) (x : (j : ℕ) → X j) :
    joinAt i (splitAt i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [splitAt]
  · simp [joinAt_other i j _ h, splitAt]

variable [∀ j, MeasurableSpace (X j)]

theorem measurable_joinAt (i : ℕ) : Measurable (joinAt (X := X) i) := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : j = i
  · subst j
    simpa only [joinAt_self] using
      (measurable_fst : Measurable fun w : X i × Other i X => w.1)
  · rw [show (fun w : X i × Other i X => joinAt i w j) = fun w => w.2 ⟨j,h⟩ from
      funext fun w => joinAt_other i j w h]
    exact (measurable_pi_apply (X := fun k : {n : ℕ // n ≠ i} => X k.1) ⟨j,h⟩).comp
      (measurable_snd : Measurable fun w : X i × Other i X => w.2)

theorem measurable_splitAt (i : ℕ) : Measurable (splitAt (X := X) i) :=
  (measurable_pi_apply i).prodMk (measurable_pi_iff.2 fun j => measurable_pi_apply j.1)

omit [∀ j, MeasurableSpace (X j)] in
theorem joinAt_preimage_pi (i : ℕ) (s : Finset ℕ) (t : (j : ℕ) → Set (X j)) :
    joinAt i ⁻¹' Set.pi (s : Set ℕ) t =
      (if i ∈ s then t i else univ) ×ˢ
        Set.pi ((s.subtype fun j => j ≠ i) : Set {n : ℕ // n ≠ i}) (fun j => t j.1) := by
  let p : ℕ → Prop := fun j => j ≠ i
  let s' : Finset {n : ℕ // n ≠ i} := s.subtype p
  let L : Set (X i) := if i ∈ s then t i else univ
  let R : Set (Other i X) := Set.pi (s' : Set {n : ℕ // n ≠ i}) (fun j => t j.1)
  have hpre : joinAt i ⁻¹' Set.pi (s : Set ℕ) t = L ×ˢ R := by
    ext w
    change (∀ j ∈ (s : Set ℕ), joinAt i w j ∈ t j) ↔
      w.1 ∈ L ∧ ∀ j ∈ (s' : Set {n : ℕ // n ≠ i}), w.2 j ∈ t j.1
    constructor
    · intro h
      constructor
      · by_cases hi : i ∈ s
        · simpa [L,hi] using h i hi
        · simp [L,hi]
      · intro j hj
        have hs : j.1 ∈ s := by simpa [s'] using hj
        simpa only [joinAt_other i j.1 w j.2] using h j.1 hs
    · intro h j hj
      by_cases he : j = i
      · subst j
        have hi : i ∈ s := hj
        simpa [L,hi] using h.1
      · have hs : (⟨j,he⟩ : {n : ℕ // n ≠ i}) ∈ s' := by simpa [s'] using hj
        rw [joinAt_other i j w he]
        exact h.2 ⟨j,he⟩ hs
  exact hpre

omit [∀ j, MeasurableSpace (X j)] in
theorem joinAt_finprod {M : Type*} [CommMonoid M]
    (i : ℕ) (s : Finset ℕ) (f : ℕ → M) :
    (∏ j ∈ s.subtype (fun j => j ≠ i), f j.1) = ∏ j ∈ s.erase i, f j := by
  rw [Finset.prod_subtype_eq_prod_filter]
  congr 1
  ext j
  simp [Finset.mem_erase, and_comm]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal MeasureTheory
open MeasureTheory Set Function

namespace InvariantsUniversality.Transport.ProductMonge

open InvariantsUniversality.Transport.ConditionalRead

variable {X : ℕ → Type*}

variable [∀ j, MeasurableSpace (X j)]
variable (μ : (j : ℕ) → Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]

noncomputable def otherLaw (i : ℕ) : Measure (Other i X) :=
  Measure.infinitePi (fun j : {n : ℕ // n ≠ i} => μ j.1)

instance (i : ℕ) : IsProbabilityMeasure (otherLaw μ i) := by
  unfold otherLaw
  infer_instance

theorem joinAt_map (i : ℕ) :
    ((μ i).prod (otherLaw μ i)).map (joinAt i) = Measure.infinitePi μ := by
  apply Measure.eq_infinitePi μ
  intro s t ht
  let p : ℕ → Prop := fun j => j ≠ i
  let s' : Finset {n : ℕ // n ≠ i} := s.subtype p
  let L : Set (X i) := if i ∈ s then t i else univ
  let R : Set (Other i X) := Set.pi (s' : Set {n : ℕ // n ≠ i}) (fun j => t j.1)
  have hpre : joinAt i ⁻¹' Set.pi (s : Set ℕ) t = L ×ˢ R :=
    joinAt_preimage_pi i s t
  rw [Measure.map_apply (measurable_joinAt i)
    (MeasurableSet.pi s.countable_toSet fun j _ => ht j), hpre, Measure.prod_prod]
  have hR : otherLaw μ i R = ∏ j ∈ s.erase i, μ j (t j) := by
    change Measure.infinitePi (fun j : {n : ℕ // n ≠ i} => μ j.1)
      (Set.pi (s' : Set {n : ℕ // n ≠ i}) (fun j => t j.1)) = _
    rw [Measure.infinitePi_pi _ (fun j _ => ht j.1)]
    change (∏ j ∈ s.subtype p, μ j.1 (t j.1)) = _
    exact joinAt_finprod i s (fun j => μ j (t j))
  rw [hR]
  by_cases hi : i ∈ s
  · simp only [L,ite_eq_left hi]
    exact Finset.mul_prod_erase s (fun j => μ j (t j)) hi
  · simp only [L,ite_eq_right hi,measure_univ,one_mul,Finset.erase_eq_of_notMem hi]

theorem splitAt_map (i : ℕ) :
    (Measure.infinitePi μ).map (splitAt i) = (μ i).prod (otherLaw μ i) := by
  rw [← joinAt_map μ i,Measure.map_map (measurable_splitAt i) (measurable_joinAt i)]
  rw [show splitAt (X := X) i ∘ joinAt i = id from funext (splitAt_joinAt i), Measure.map_id]

private theorem rotate_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (a : Measure A) (b : Measure B) (c : Measure C)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] :
    (((a.prod b).prod c).map (fun w : (A × B) × C => ((w.1.1,w.2),w.1.2))) =
      (a.prod c).prod b := by
  apply Measure.ext_prod₃'
  intro s t u hs ht hu
  rw [Measure.map_apply (by fun_prop) ((hs.prod ht).prod hu)]
  have hpre : (fun w : (A × B) × C => ((w.1.1,w.2),w.1.2)) ⁻¹'
      ((s ×ˢ t) ×ˢ u) = ((s ×ˢ u) ×ˢ t) := by
    ext w
    simp [and_assoc,and_comm,and_left_comm]
  rw [hpre]
  simp only [Measure.prod_prod]
  ac_rfl

theorem forward_spare_of_atomless_coordinate (i : ℕ)
    [StandardBorelSpace (X i)] [Nonempty (X i)] [NullSingletonClass (μ i)] :
    ∃ (S : ((j : ℕ) → X j) → (j : ℕ) → X j) (U : ((j : ℕ) → X j) → ℝ),
      Measurable S ∧ Measurable U ∧ (∀ x j, j ≠ i → S x j = x j) ∧
      (Measure.infinitePi μ).map (fun x => (S x,U x)) =
        (Measure.infinitePi μ).prod uniformReal := by
  obtain ⟨V,hV,hVr⟩ := exists_uniform_read (μ i)
  obtain ⟨T,hT,hTr⟩ := exists_uniform_sample ((μ i).prod uniformReal)
  let H := T ∘ V
  have hH : Measurable H := hT.comp hV
  have hHr : (μ i).map H = (μ i).prod uniformReal := by
    change (μ i).map (T ∘ V) = _
    rw [← Measure.map_map hT hV,hVr,hTr]
  let S (x : (j : ℕ) → X j) := joinAt i ((H (x i)).1, (splitAt i x).2)
  let U (x : (j : ℕ) → X j) := (H (x i)).2
  have hS : Measurable S :=
    (measurable_joinAt i).comp
      ((hH.comp (measurable_pi_apply i)).fst.prodMk (measurable_splitAt i).snd)
  have hU : Measurable U := (hH.comp (measurable_pi_apply i)).snd
  refine ⟨S,U,hS,hU,?_,?_⟩
  · intro x j h
    exact joinAt_other i j ((H (x i)).1,(splitAt i x).2) h
  · let P : ((X i × ℝ) × Other i X) → (X i × Other i X) × ℝ :=
      fun w => ((w.1.1,w.2),w.1.2)
    have hP : Measurable P := by fun_prop
    let J : (X i × Other i X) × ℝ → ((j : ℕ) → X j) × ℝ :=
      Prod.map (joinAt i) id
    have hJ : Measurable J := (measurable_joinAt i).prodMap measurable_id
    change (Measure.infinitePi μ).map
      (J ∘ P ∘ Prod.map H id ∘ splitAt i) = _
    rw [← Measure.map_map hJ (hP.comp ((hH.prodMap measurable_id).comp (measurable_splitAt i))),
      ← Measure.map_map hP ((hH.prodMap measurable_id).comp (measurable_splitAt i)),
      ← Measure.map_map (hH.prodMap measurable_id) (measurable_splitAt i),splitAt_map μ i]
    rw [← Measure.map_prod_map _ _ hH measurable_id,hHr,Measure.map_id]
    rw [show (((μ i).prod uniformReal).prod (otherLaw μ i)).map P =
        ((μ i).prod (otherLaw μ i)).prod uniformReal from rotate_map _ _ _]
    change (((μ i).prod (otherLaw μ i)).prod uniformReal).map (Prod.map (joinAt i) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_joinAt i) measurable_id,
      joinAt_map μ i,Measure.map_id]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal MeasureTheory Topology
open MeasureTheory Set Function
open InvariantsUniversality.Transport.ConditionalRead

namespace InvariantsUniversality.Transport.ProductMonge

variable {X : ℕ → Type*} [∀ j, MeasurableSpace (X j)]

abbrev Profile (X : ℕ → Type*) := (j : ℕ) → X j

def Eventually (R : (j : ℕ) → Set (X j × X j)) : Set (Profile X × Profile X) :=
  {p | ∃ n : ℕ, ∀ j : ℕ, n ≤ j → (p.1 j,p.2 j) ∈ R j}

theorem measurableSet_eventually (R : (j : ℕ) → Set (X j × X j))
    (hR : ∀ j, MeasurableSet (R j)) : MeasurableSet (Eventually R) := by
  have hs : Eventually R =
      ⋃ n : ℕ, ⋂ j : ℕ, {p : Profile X × Profile X | n ≤ j → (p.1 j,p.2 j) ∈ R j} := by
    ext p
    simp [Eventually]
  rw [hs]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j => ?_
  by_cases h : n ≤ j
  · have h₁ : Measurable (fun p : Profile X × Profile X => p.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have h₂ : Measurable (fun p : Profile X × Profile X => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    rw [show {p : Profile X × Profile X | n ≤ j → (p.1 j,p.2 j) ∈ R j} =
        (fun p : Profile X × Profile X => (p.1 j,p.2 j)) ⁻¹' R j from by ext p; simp [h]]
    exact (h₁.prodMk h₂) (hR j)
  · have he : {p : Profile X × Profile X | n ≤ j → (p.1 j,p.2 j) ∈ R j} = univ :=
      Set.eq_univ_of_forall (fun _ => fun h' => (h h').elim)
    rw [he]
    exact MeasurableSet.univ

omit [∀ j, MeasurableSpace (X j)] in
theorem eventually_trans (R : (j : ℕ) → Set (X j × X j))
    (htrans : ∀ j (x y z : X j), (x,y) ∈ R j → (y,z) ∈ R j → (x,z) ∈ R j)
    {x y z : Profile X} (hxy : (x,y) ∈ Eventually R) (hyz : (y,z) ∈ Eventually R) :
    (x,z) ∈ Eventually R := by
  obtain ⟨a,ha⟩ := hxy
  obtain ⟨b,hb⟩ := hyz
  exact ⟨max a b,fun j hj => htrans j (x j) (y j) (z j)
    (ha j ((le_max_left a b).trans hj)) (hb j ((le_max_right a b).trans hj))⟩

theorem replay_every_borel_order_coupling [∀ j, StandardBorelSpace (X j)]
    (R : (j : ℕ) → Set (X j × X j)) (hR : ∀ j, MeasurableSet (R j))
    (hrefl : ∀ j (x : X j), (x,x) ∈ R j)
    (htrans : ∀ j (x y z : X j), (x,y) ∈ R j → (y,z) ∈ R j → (x,z) ∈ R j)
    (μ : (j : ℕ) → Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ℕ) [NullSingletonClass (μ i)] (ν : Measure (Profile X))
    (q : Measure ((Profile X) × (Profile X)))
    (hq₁ : q.map Prod.fst = Measure.infinitePi μ) (hq₂ : q.map Prod.snd = ν) :
    ∃ T : (Profile X) → (Profile X), Measurable T ∧
      (Measure.infinitePi μ).map T = ν ∧
      q.real (Eventually R) ≤ (Measure.infinitePi μ).real
        ((fun x : (Profile X) => (x,T x)) ⁻¹' (Eventually R)) := by
  let P : Measure (Profile X) := Measure.infinitePi μ
  have hqprob : IsProbabilityMeasure q := by
    refine ⟨?_⟩
    have h := congrArg (fun p : Measure (Profile X) => p univ) hq₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h.trans measure_univ
  let : IsProbabilityMeasure q := hqprob
  let : Nonempty (X i) := nonempty_of_isProbabilityMeasure (μ i)
  let : Nonempty (Profile X) := nonempty_of_isProbabilityMeasure P
  obtain ⟨S,U,hS,hU,hfix,hRead⟩ := forward_spare_of_atomless_coordinate μ i
  obtain ⟨K,hK,hLaw⟩ := exists_standardBorel_replay q
  have hfst : q.fst = P := hq₁
  rw [hfst] at hLaw
  let G : (Profile X) → (Profile X) × ℝ := fun x => (S x,U x)
  let Q : (Profile X) × ℝ → (Profile X) × (Profile X) := fun v => (v.1,K v)
  let J := Q ∘ G
  let T : (Profile X) → (Profile X) := K ∘ G
  have hG : Measurable G := hS.prodMk hU
  have hQ : Measurable Q := measurable_fst.prodMk hK
  have hJ : Measurable J := hQ.comp hG
  have hT : Measurable T := hK.comp hG
  have hJq : P.map J = q := by
    change P.map (Q ∘ G) = q
    rw [← Measure.map_map hQ hG,show P.map G = P.prod uniformReal from hRead]
    exact hLaw
  have hTarget : P.map T = ν := by
    change P.map (Prod.snd ∘ J) = ν
    rw [← Measure.map_map measurable_snd hJ,hJq,hq₂]
  refine ⟨T,hT,hTarget,?_⟩
  have hsub : J ⁻¹' (Eventually R) ⊆
      (fun x : (Profile X) => (x,T x)) ⁻¹' (Eventually R) := by
    intro x hx
    have hxS : (x,S x) ∈ (Eventually R) := by
      refine ⟨i+1,?_⟩
      intro j hj
      have hn : j ≠ i := ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self i) hj)
      change (x j, S x j) ∈ R j
      rw [hfix x j hn]
      exact hrefl j (x j)
    exact eventually_trans R htrans hxS hx
  change q.real (Eventually R) ≤ P.real ((fun x => (x,T x)) ⁻¹' (Eventually R))
  rw [← hJq,measureReal_def,Measure.map_apply hJ (measurableSet_eventually R hR),
    ← measureReal_def]
  exact measureReal_mono hsub (measure_ne_top _ _)

noncomputable def randomizedBorelOrderScores (R : (j : ℕ) → Set (X j × X j)) (a b : Measure (Profile X)) : Set ℝ :=
  {v | ∃ q : Measure ((Profile X) × (Profile X)), q.map Prod.fst = a ∧
    q.map Prod.snd = b ∧ q.real (Eventually R) = v}

noncomputable def deterministicBorelOrderScores (R : (j : ℕ) → Set (X j × X j)) (a b : Measure (Profile X)) : Set ℝ :=
  {v | ∃ T : (Profile X) → (Profile X), Measurable T ∧ a.map T = b ∧
    a.real ((fun x : (Profile X) => (x,T x)) ⁻¹' (Eventually R)) = v}

theorem equal_borel_order_values_and_attainment [∀ j, StandardBorelSpace (X j)]
    (R : (j : ℕ) → Set (X j × X j)) (hR : ∀ j, MeasurableSet (R j))
    (hrefl : ∀ j (x : X j), (x,x) ∈ R j)
    (htrans : ∀ j (x y z : X j), (x,y) ∈ R j → (y,z) ∈ R j → (x,z) ∈ R j)
    (μ : (j : ℕ) → Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ℕ) [NullSingletonClass (μ i)]
    (ν : Measure (Profile X)) [IsProbabilityMeasure ν] :
    let A := deterministicBorelOrderScores R (Measure.infinitePi μ) ν
    let B := randomizedBorelOrderScores R (Measure.infinitePi μ) ν
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  let P : Measure (Profile X) := Measure.infinitePi μ
  let A := deterministicBorelOrderScores R P ν
  let B := randomizedBorelOrderScores R P ν
  change sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B))
  have hAB : A ⊆ B := by
    rintro _ ⟨T,hT,hTarget,rfl⟩
    let J : (Profile X) → (Profile X) × (Profile X) := fun x => (x,T x)
    have hJ : Measurable J := measurable_id.prodMk hT
    refine ⟨P.map J,?_,?_,?_⟩
    · rw [Measure.map_map measurable_fst hJ]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hJ]
      exact hTarget
    · rw [measureReal_def,Measure.map_apply hJ (measurableSet_eventually R hR),
        ← measureReal_def]
  have hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
    rintro _ ⟨q,hq₁,hq₂,rfl⟩
    obtain ⟨T,hT,hTarget,hScore⟩ :=
      replay_every_borel_order_coupling R hR hrefl htrans μ i ν q hq₁ hq₂
    exact ⟨_,⟨T,hT,hTarget,rfl⟩,hScore⟩
  have hB : B.Nonempty := by
    refine ⟨(P.prod ν).real (Eventually R),P.prod ν,?_,?_,rfl⟩
    · rw [Measure.map_fst_prod,measure_univ,one_smul]
    · rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hA : A.Nonempty := by
    obtain ⟨b,hb⟩ := hB
    obtain ⟨a,ha,_⟩ := hBA b hb
    exact ⟨a,ha⟩
  have hBd : BddAbove B := by
    refine ⟨1,?_⟩
    rintro _ ⟨q,hq₁,_,rfl⟩
    have hq : IsProbabilityMeasure q := by
      refine ⟨?_⟩
      have h := congrArg (fun p : Measure (Profile X) => p univ) hq₁
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
      exact h.trans measure_univ
    let : IsProbabilityMeasure q := hq
    exact measureReal_le_one
  have hAd : BddAbove A := hBd.mono hAB
  have heq : sSup A = sSup B := by
    refine le_antisymm (csSup_le hA (fun a ha => le_csSup hBd (hAB ha))) ?_
    apply csSup_le hB
    intro b hb
    obtain ⟨a,ha,h⟩ := hBA b hb
    exact h.trans (le_csSup hAd ha)
  refine ⟨heq,?_⟩
  constructor
  · intro h
    rw [← heq]
    exact hAB h
  · intro h
    obtain ⟨a,ha,h⟩ := hBA _ h
    have he : a = sSup B := le_antisymm (le_csSup hBd (hAB ha)) h
    rw [heq,← he]
    exact ha

def inheritedRealOrder (e : (j : ℕ) → X j → ℝ) (j : ℕ) : Set (X j × X j) :=
  {p | e j p.1 ≤ e j p.2}

theorem equal_borel_suborder_values_and_attainment [∀ j, StandardBorelSpace (X j)]
    (e : (j : ℕ) → X j → ℝ) (he : ∀ j, Measurable (e j))
    (μ : (j : ℕ) → Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ℕ) [NullSingletonClass (μ i)]
    (ν : Measure (Profile X)) [IsProbabilityMeasure ν] :
    let A := deterministicBorelOrderScores (inheritedRealOrder e) (Measure.infinitePi μ) ν
    let B := randomizedBorelOrderScores (inheritedRealOrder e) (Measure.infinitePi μ) ν
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  apply equal_borel_order_values_and_attainment (inheritedRealOrder e) _ _ _ μ i ν
  · intro j
    exact measurableSet_le ((he j).comp measurable_fst) ((he j).comp measurable_snd)
  · intro j x
    change e j x ≤ e j x
    exact le_rfl
  · intro j x y z hxy hyz
    exact (show e j x ≤ e j y from hxy).trans (show e j y ≤ e j z from hyz)

end InvariantsUniversality.Transport.ProductMonge

public section

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 700000 in
theorem causal_fresh_product_transport {X Y : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] [Nonempty (∀ i, X i)]
    (μ : (i : ℕ) → Measure (X i)) (ν : (i : ℕ) → Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {F : (∀ i, X i) → (∀ i, Y i)} (hF : Measurable F)
    (hC : ∀ j x y, (∀ i ≤ j, x i = y i) → F x j = F y j)
    (hStep : ∀ j (w : Other j X),
      (μ j).map (fun u : X j => F (joinAt j (u,w)) j) = ν j) :
    (Measure.infinitePi μ).map F = Measure.infinitePi ν := by
  classical
  let P := Measure.infinitePi μ
  let x₀ : (i : ℕ) → X i := Classical.choice inferInstance
  apply Measure.eq_infinitePi
  intro s t ht
  induction s using Finset.induction_on_max with
  | empty =>
    have he : Set.pi ((∅ : Finset ℕ) : Set ℕ) t = univ := by ext; simp [Set.pi]
    rw [he,Measure.map_apply hF MeasurableSet.univ,preimage_univ,measure_univ,Finset.prod_empty]
  | insert j s hj ih =>
    have hNot : j ∉ s := fun h => (lt_irrefl j) (hj j h)
    let B : Set (Other j X) := (fun w => F (joinAt j (x₀ j,w))) ⁻¹' Set.pi (s : Set ℕ) t
    let G : X j × Other j X → (i : ℕ) → Y i := F ∘ joinAt j
    have hG : Measurable G := hF.comp (measurable_joinAt j)
    have hCj (u : X j) (w : Other j X) (k : ℕ) (hk : k ∈ s) :
        G (u,w) k = G (x₀ j,w) k := by
      apply hC k
      intro i hi
      have hh : i ≠ j := ne_of_lt (hi.trans_lt (hj k hk))
      exact (joinAt_other j i (u,w) hh).trans (joinAt_other j i (x₀ j,w) hh).symm
    have hBox : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    have hBox' : MeasurableSet (Set.pi ((insert j s : Finset ℕ) : Set ℕ) t) :=
      MeasurableSet.pi (insert j s).countable_toSet fun i _ => ht i
    have hB : MeasurableSet B := (hG.comp (measurable_const.prodMk measurable_id)) hBox
    have hP₁ : P.map F (Set.pi (s : Set ℕ) t) = (otherLaw μ j) B := by
      change (Measure.infinitePi μ).map F (Set.pi (s : Set ℕ) t) = _
      rw [← joinAt_map μ j,Measure.map_map hF (measurable_joinAt j),
        Measure.map_apply hG hBox]
      have he : G ⁻¹' Set.pi (s : Set ℕ) t = univ ×ˢ B := by
        ext w
        simp only [mem_preimage,mem_prod,mem_univ,true_and,B,Set.mem_pi]
        constructor
        · intro hh k hk
          change G (x₀ j,w.2) k ∈ t k
          rw [← hCj w.1 w.2 k hk]
          exact hh k hk
        · intro hh k hk
          change G (w.1,w.2) k ∈ t k
          rw [hCj w.1 w.2 k hk]
          exact hh k hk
      rw [he,Measure.prod_prod,measure_univ,one_mul]
    have hSec (w : Other j X) :
        μ j ((fun u : X j => (u,w)) ⁻¹' (G ⁻¹' Set.pi ((insert j s : Finset ℕ) : Set ℕ) t)) =
          B.indicator (fun _ => ν j (t j)) w := by
      have he : (fun u : X j => (u,w)) ⁻¹'
          (G ⁻¹' Set.pi ((insert j s : Finset ℕ) : Set ℕ) t) =
          if w ∈ B then (fun u : X j => G (u,w) j) ⁻¹' t j else ∅ := by
        ext u
        by_cases hw : w ∈ B
        · simp only [ite_eq_left hw,mem_preimage,Set.mem_pi,Finset.coe_insert,mem_insert_iff]
          refine ⟨fun hh => hh j (Or.inl rfl),?_⟩
          intro hu k hks
          rcases hks with rfl | hk
          · exact hu
          · rw [hCj u w k hk]
            exact hw k hk
        · simp only [ite_eq_right hw,mem_preimage,mem_empty_iff_false,iff_false]
          intro h
          apply hw
          intro k hk
          change G (x₀ j,w) k ∈ t k
          rw [← hCj u w k hk]
          exact h k (Finset.mem_insert_of_mem hk)
      rw [he]
      by_cases hw : w ∈ B
      · have hfun : Measurable (fun u : X j => G (u,w) j) :=
          (measurable_pi_apply j).comp (hG.comp measurable_prodMk_right)
        rw [ite_eq_left hw,Set.indicator_of_mem hw,← Measure.map_apply hfun (ht j)]
        exact congrArg (fun ξ : Measure (Y j) => ξ (t j)) (hStep j w)
      · rw [ite_eq_right hw,Set.indicator_of_notMem hw,measure_empty]
    change (Measure.infinitePi μ).map F (Set.pi ((insert j s : Finset ℕ) : Set ℕ) t) = _
    rw [← joinAt_map μ j,Measure.map_map hF (measurable_joinAt j),Measure.map_apply hG hBox',
      Measure.prod_apply_symm (hG hBox')]
    simp_rw [hSec]
    rw [lintegral_indicator_const hB,← hP₁,Finset.prod_insert hNot,ih]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 700000 in

theorem causal_word_replay_law {A : Type*} {B X D : ℕ → Type*}
    [MeasurableSpace A] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (D i)] [Nonempty (∀ i, D i)]
    (P : (j : ℕ) → B j → Measure (X j)) [∀ j b, IsProbabilityMeasure (P j b)]
    (δ : (j : ℕ) → Measure (D j)) [∀ j, IsProbabilityMeasure (δ j)]
    {old : (A × (∀ i, D i)) → (∀ i, B i)} {new : A → (∀ i, B i)}
    (hold : Measurable old) (hnew : Measurable new)
    (hC : ∀ a j (d d' : ∀ i, D i), (∀ k < j, d k = d' k) → old (a,d) j = old (a,d') j)
    (W : (j : ℕ) → B j × ℝ → X j) (hW : ∀ j, Measurable (W j))
    (hWlaw : ∀ j b, ConditionalRead.uniformReal.map (fun u => W j (b,u)) = P j b)
    (T : (j : ℕ) → (B j × B j) × (X j × D j) → X j) (hT : ∀ j, Measurable (T j))
    (hTlaw : ∀ j b c, ((P j b).prod (δ j)).map (fun z => T j ((b,c),z)) = P j c) :
    ∃ F : A × ((j : ℕ) → ℝ × D j) → (∀ j, X j), Measurable F ∧
      (∀ a v j, F (a,v) j =
        T j ((old (a,(fun k => (v k).2)) j,new a j),
          (W j (old (a,(fun k => (v k).2)) j,(v j).1),(v j).2))) ∧
      (∀ a, (Measure.infinitePi (fun j => ConditionalRead.uniformReal.prod (δ j))).map
        (fun v => F (a,v)) = Measure.infinitePi (fun j => P j (new a j))) := by
  let E (j : ℕ) := ℝ × D j
  let g (v : ∀ j, E j) (k : ℕ) := (v k).2
  let F (z : A × (∀ j, E j)) (j : ℕ) :=
    T j ((old (z.1,g z.2) j,new z.1 j),
      (W j (old (z.1,g z.2) j,(z.2 j).1),(z.2 j).2))
  have hg : Measurable g := Measurable.of_eval fun k => measurable_snd.comp (measurable_pi_apply k)
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro j
    let oldread (z : A × (∀ j, E j)) := old (z.1,g z.2) j
    have ho : Measurable oldread := (measurable_pi_apply j).comp
      (hold.comp (measurable_fst.prodMk (hg.comp measurable_snd)))
    have hn : Measurable (fun z : A × (∀ j, E j) => new z.1 j) :=
      (measurable_pi_apply j).comp (hnew.comp measurable_fst)
    have hv : Measurable (fun z : A × (∀ j, E j) => z.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact (hT j).comp ((ho.prodMk hn).prodMk
      (((hW j).comp (ho.prodMk hv.fst)).prodMk hv.snd))
  refine ⟨F,hF,fun _ _ _ => rfl,?_⟩
  intro a
  have hn : Nonempty (∀ i, E i) := by
    obtain ⟨d⟩ := (inferInstance : Nonempty (∀ i, D i))
    exact ⟨fun j => (0,d j)⟩
  apply causal_fresh_product_transport (fun j => ConditionalRead.uniformReal.prod (δ j))
    (fun j => P j (new a j)) (hF.comp measurable_prodMk_left)
  · intro j x y h
    have hO := hC a j (g x) (g y) (fun i hi => congrArg Prod.snd (h i hi.le))
    change T j ((old (a,g x) j,new a j),(W j (old (a,g x) j,(x j).1),(x j).2)) =
      T j ((old (a,g y) j,new a j),(W j (old (a,g y) j,(y j).1),(y j).2))
    rw [hO,h j le_rfl]
  · intro j w
    let anchor : ∀ k, E k := Classical.choice hn
    let b := old (a,g (joinAt j (anchor j,w))) j
    let c := new a j
    have he (z : E j) : old (a,g (joinAt j (z,w))) j = b := by
      apply hC a j
      intro k hk
      have hkj := ne_of_lt hk
      change (joinAt j (z,w) k).2 = (joinAt j (anchor j,w) k).2
      rw [joinAt_other j k _ hkj,joinAt_other j k _ hkj]
    have hForm : (fun z : E j => F (a,joinAt j (z,w)) j) =
        (fun z => T j ((b,c),z)) ∘ Prod.map (fun u => W j (b,u)) id := by
      funext z
      dsimp only [Function.comp_apply,F,Prod.map]
      rw [he z,joinAt_self]
      cases z
      rfl
    have hA : Measurable (fun z : X j × D j => T j ((b,c),z)) :=
      (hT j).comp measurable_prodMk_left
    have hB : Measurable (fun u : ℝ => W j (b,u)) :=
      (hW j).comp measurable_prodMk_left
    change (ConditionalRead.uniformReal.prod (δ j)).map
      (fun z => F (a,joinAt j (z,w)) j) = P j c
    rw [hForm,← Measure.map_map hA (hB.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hB measurable_id,hWlaw,Measure.map_id,hTlaw]

theorem map_product_of_fiber_law {A B X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    (κ : Measure A) (δ : Measure B) [SFinite δ] {F : A × B → X} (hF : Measurable F)
    (K : A → Measure X) (hK : ∀ a, δ.map (fun z => F (a,z)) = K a) :
    (κ.prod δ).map F = κ.bind K := by
  rw [Measure.prod_eq_of_sfinite,Measure.map_bind Measurable.map_prodMk_left.aemeasurable hF.aemeasurable]
  congr 1
  funext a
  rw [Measure.map_map hF measurable_prodMk_left]
  exact hK a

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem map_physical_label_kernel_and_spare {A B C D X : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace X]
    (κ : Measure A) (δ : Measure B) (σ : Measure C) (τ : Measure D)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure δ]
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    {F : A × B → X} {label : A → C} {spare : A → D}
    (hF : Measurable F) (hl : Measurable label) (hs : Measurable spare)
    (K : C → Measure X) [∀ c, IsProbabilityMeasure (K c)] (hK : Measurable K)
    (hLabel : κ.map (fun a => (label a,spare a)) = σ.prod τ)
    (hLaw : ∀ a, δ.map (fun q => F (a,q)) = K (label a)) :
    (κ.prod δ).map (fun q => (F q,spare q.1)) = (σ.bind K).prod τ := by
  let G (q : A × B) := (F q,spare q.1)
  have hG : Measurable G := hF.prodMk (hs.comp measurable_fst)
  apply Measure.ext_prod
  intro S L hS hL
  change (κ.prod δ).map G (S ×ˢ L) = _
  rw [Measure.map_apply hG (hS.prod hL),Measure.prod_apply (hG (hS.prod hL))]
  let V (z : C × D) := L.indicator (fun _ => K z.1 S) z.2
  have hV : Measurable V := by
    have h : V = (Prod.snd ⁻¹' L).indicator (fun z : C × D => K z.1 S) := rfl
    rw [h]
    exact (((Measure.measurable_coe hS).comp hK).comp measurable_fst).indicator (measurable_snd hL)
  have hRow (a : A) : δ (Prod.mk a ⁻¹' (G ⁻¹' (S ×ˢ L))) = V (label a,spare a) := by
    have hFun : Measurable (fun q => F (a,q)) := hF.comp measurable_prodMk_left
    have hset : Prod.mk a ⁻¹' (G ⁻¹' (S ×ˢ L)) =
        if spare a ∈ L then (fun q => F (a,q)) ⁻¹' S else ∅ := by
      ext b
      by_cases hb : spare a ∈ L <;> simp [G,hb]
    rw [hset]
    by_cases ha : spare a ∈ L
    · rw [ite_eq_left ha,← Measure.map_apply hFun hS,hLaw]
      exact (Set.indicator_of_mem ha (fun _ : D => K (label a) S)).symm
    · rw [ite_eq_right ha,measure_empty]
      exact (Set.indicator_of_notMem ha (fun _ : D => K (label a) S)).symm
  simp_rw [hRow]
  rw [← lintegral_map hV (hl.prodMk hs),hLabel,
    lintegral_prod V hV.aemeasurable]
  have hv (c : C) : ∫⁻ u, V (c,u) ∂τ = K c S * τ L :=
    lintegral_indicator_const hL (K c S)
  simp_rw [hv]
  have hMe : Measurable (fun c => K c S) := (Measure.measurable_coe hS).comp hK
  calc
    _ = (∫⁻ c, K c S ∂σ) * τ L := lintegral_mul_const _ hMe
    _ = _ := by rw [Measure.prod_prod,Measure.bind_apply hS hK.aemeasurable]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical
open MeasureTheory Function Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem pow_two_mul_odd_injective {a b k l : Nat}
    (h : 2^a * (2*k+1) = 2^b * (2*l+1)) : a = b ∧ k = l := by
  have hs (j i : Nat) : 2^(j+1)*(2*i+1) = 2 * (2^j*(2*i+1)) := by
    rw [pow_succ]
    ac_rfl
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simp only [pow_zero,one_mul] at h
      exact ⟨rfl,by omega⟩
    | succ b =>
      rw [hs] at h
      simp only [pow_zero,one_mul] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [hs] at h
      simp only [pow_zero,one_mul] at h
      omega
    | succ b =>
      rw [hs,hs] at h
      have h' : 2^a * (2*k+1) = 2^b * (2*l+1) := by omega
      obtain ⟨e,hkl⟩ := ih h'
      exact ⟨congrArg Nat.succ e,hkl⟩

def donorAddress : (Nat × Nat) ⊕ Nat → Nat
  | .inl (j,k) => 4*2^j*(2*k+1)+1
  | .inr k => 4*k+3

theorem donorAddress_injective : Injective donorAddress := by
  intro a b h
  rcases a with ⟨j,k⟩|k <;> rcases b with ⟨j',k'⟩|k'
  · have he : 2^j * (2*k+1) = 2^j' * (2*k'+1) := by
      change 4*2^j*(2*k+1)+1 = 4*2^j'*(2*k'+1)+1 at h
      simp only [Nat.mul_assoc] at h
      omega
    obtain ⟨hj,hk⟩ := pow_two_mul_odd_injective he
    cases hj
    cases hk
    rfl
  · change 4*2^j*(2*k+1)+1 = 4*k'+3 at h
    simp only [Nat.mul_assoc] at h
    omega
  · change 4*k+3 = 4*2^j'*(2*k'+1)+1 at h
    simp only [Nat.mul_assoc] at h
    omega
  · change 4*k+3 = 4*k'+3 at h
    have he : k=k' := by omega
    cases he
    rfl

theorem donor_strictly_later (j k : Nat) : j < donorAddress (.inl (j,k)) := by
  have hpow : j < 2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  calc
    j < 2^j := hpow
    _ ≤ 4*2^j := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ 4*2^j*(2*k+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ donorAddress (.inl (j,k)) := Nat.le_succ _

def fairReadAddress : Nat ⊕ ((Nat × Nat) ⊕ Nat) → Nat
  | .inl j => 2*j
  | .inr d => 2*donorAddress d+1

theorem fairReadAddress_injective : Injective fairReadAddress := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change 2*a = 2*b at h
      exact congrArg Sum.inl (by omega : a=b)
    | inr b =>
      change 2*a = 2*donorAddress b+1 at h
      omega
  | inr a =>
    cases b with
    | inl b =>
      change 2*donorAddress a+1 = 2*b at h
      omega
    | inr b =>
      change 2*donorAddress a+1 = 2*donorAddress b+1 at h
      exact congrArg Sum.inr (donorAddress_injective (by omega))

theorem iid_map_injective_read {I J A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {e : I → J} (he : Injective e) :
    (Measure.infinitePi (fun _ : J => μ)).map (fun x i => x (e i)) =
      Measure.infinitePi (fun _ : I => μ) := by
  classical
  let E : I ≃ Set.range e := Equiv.ofInjective e he
  let C := MeasurableEquiv.piCongrLeft (fun _ : Set.range e => A) E
  have hm : (Measure.infinitePi (fun _ : I => μ)).map C =
      Measure.infinitePi (fun _ : Set.range e => μ) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Set.range e => μ) E
  have hs : (Measure.infinitePi (fun _ : J => μ)).map (Set.range e).domRestrict =
      Measure.infinitePi (fun _ : Set.range e => μ) :=
    Measure.infinitePi_map_restrict' (fun _ : J => μ)
  have hr : Measurable ((Set.range e).domRestrict : (J → A) → (Set.range e → A)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply j.1
  have hi := congrArg (Measure.map C.symm) hm
  rw [Measure.map_map C.symm.measurable C.measurable,
    show (C.symm ∘ C) = id from funext C.symm_apply_apply,Measure.map_id] at hi
  change (Measure.infinitePi (fun _ : J => μ)).map (C.symm ∘ (Set.range e).domRestrict) = _
  rw [← Measure.map_map C.symm.measurable hr,hs,← hi]

theorem exact_joint_donor_law {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : Nat => μ)).map (fun x d => x (fairReadAddress d)) =
      Measure.infinitePi (fun _ : Nat ⊕ ((Nat × Nat) ⊕ Nat) => μ) :=
  iid_map_injective_read μ fairReadAddress_injective

end InvariantsUniversality.Transport.ProductMonge

open scoped ENNReal
open Function MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

def unzip {I : Type*} {A B : I → Type*} (z : ∀ i, A i × B i) :
    (∀ i, A i) × (∀ i, B i) :=
  (fun i => (z i).1, fun i => (z i).2)

theorem measurable_unzip {I : Type*} {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    Measurable (unzip (A := A) (B := B)) := by
  unfold unzip
  fun_prop

private def boxSpanning {I : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    (m : Measure (∀ i, A i)) [IsFiniteMeasure m] :
    m.FiniteSpanningSetsIn (Set.pi univ '' Set.pi univ (fun i => {s : Set (A i) | MeasurableSet s})) where
  set _ := univ
  set_mem _ := ⟨fun _ => univ,fun _ _ => MeasurableSet.univ,by simp⟩
  finite _ := measure_lt_top _ _
  spanning := Set.iUnion_const Set.univ

private theorem generateFrom_countable_boxes {I : Type*} [Countable I]
    {A : I → Type*} [∀ i, MeasurableSpace (A i)] :
    MeasurableSpace.generateFrom
      (Set.pi univ '' Set.pi univ (fun i => {s : Set (A i) | MeasurableSet s})) =
        MeasurableSpace.pi := by
  classical
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s,hs,rfl⟩
    exact MeasurableSet.pi Set.countable_univ hs
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,s,hs,rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨Function.update (fun _ => univ) i s,?_,Set.univ_pi_update_univ i s⟩
    intro j _
    by_cases h : j = i
    · subst j; simpa using hs
    · simp [Function.update_of_ne h]

theorem infinitePi_map_unzip {I : Type*} [Countable I] {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : (i : I) → Measure (A i)) (ν : (i : I) → Measure (B i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (fun i => (μ i).prod (ν i))).map unzip =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  symm
  refine Measure.prod_eq_generateFrom generateFrom_countable_boxes generateFrom_countable_boxes
    isPiSystem_pi isPiSystem_pi (boxSpanning _) (boxSpanning _) ?_
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have hsm (i : I) : MeasurableSet (s i) := hs i (mem_univ i)
  have htm (i : I) : MeasurableSet (t i) := ht i (mem_univ i)
  rw [Measure.map_apply measurable_unzip (MeasurableSet.prod
    (MeasurableSet.pi Set.countable_univ (by simp [hsm]))
    (MeasurableSet.pi Set.countable_univ (by simp [htm])))]
  have e : unzip ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
      Set.univ.pi (fun i => s i ×ˢ t i) := by
    ext z
    simp [unzip,Set.mem_pi,forall_and]
  rw [e,Measure.infinitePi_pi_univ _ (fun i => (hsm i).prod (htm i)),
    Measure.infinitePi_pi_univ _ hsm,Measure.infinitePi_pi_univ _ htm]
  simp only [Measure.prod_prod]
  have ha : (∏' i, μ i (s i)) ≠ ∞ := by
    rw [← Measure.infinitePi_pi_univ _ hsm]
    exact measure_ne_top _ _
  have hb : (∏' i, ν i (t i)) ≠ ∞ := by
    rw [← Measure.infinitePi_pi_univ _ htm]
    exact measure_ne_top _ _
  have h1 : HasProd (fun i => μ i (s i)) (∏' i, μ i (s i)) :=
    (ENNReal.multipliable_of_le_one fun i => prob_le_one).hasProd
  have h2 : HasProd (fun i => ν i (t i)) (∏' i, ν i (t i)) :=
    (ENNReal.multipliable_of_le_one fun i => prob_le_one).hasProd
  have h3 : HasProd (fun i => μ i (s i) * ν i (t i))
      ((∏' i, μ i (s i)) * (∏' i, ν i (t i))) := by
    unfold HasProd at *
    simpa only [Finset.prod_mul_distrib] using ENNReal.Tendsto.mul h1 (.inr hb) h2 (.inr ha)
  exact h3.tprod_eq

def zip {I : Type*} {A B : I → Type*}
    (z : (∀ i, A i) × (∀ i, B i)) (i : I) : A i × B i :=
  (z.1 i,z.2 i)

theorem measurable_zip {I : Type*} {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    Measurable (zip (A := A) (B := B)) := by
  unfold zip
  fun_prop

theorem infinitePi_map_zip {I : Type*} [Countable I] {A B : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : (i : I) → Measure (A i)) (ν : (i : I) → Measure (B i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map zip =
      Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  rw [← infinitePi_map_unzip μ ν, Measure.map_map measurable_zip measurable_unzip]
  exact Measure.map_id

theorem map_fiberwise_same_law {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] (κ : Measure A) (β : Measure B) (δ : Measure D)
    [SFinite β] [SFinite δ] {f : A × B → D} (hf : Measurable f)
    (h : ∀ᵐ a ∂κ, β.map (fun b => f (a,b)) = δ) :
    (κ.prod β).map (fun p => (p.1,f p)) = κ.prod δ := by
  have hpair : Measurable fun p : A × B => (p.1,f p) := measurable_fst.prodMk hf
  ext Q hQ
  rw [Measure.map_apply hpair hQ,Measure.prod_apply (hpair hQ),Measure.prod_apply hQ]
  apply lintegral_congr_ae
  filter_upwards [h] with a hfa
  have hm : Measurable (fun b : B => f (a,b)) := hf.comp measurable_prodMk_left
  rw [← hfa,Measure.map_apply hm (measurable_prodMk_left hQ)]
  rfl

theorem measurable_reindex_product {A B I : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Nat] [MeasurableSingletonClass Nat]
    (r : A → I → Nat) (hr : ∀ i, Measurable (fun a => r a i)) :
    Measurable (fun p : A × (Nat → B) => (fun i => p.2 (r p.1 i))) := by
  apply Measurable.of_eval
  intro i
  have he : Measurable (fun p : Nat × (Nat → B) => p.2 p.1) :=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  exact he.comp (((hr i).comp measurable_fst).prodMk measurable_snd)

theorem select_iid_given_parameter {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Nat] [MeasurableSingletonClass Nat]
    (κ : Measure A) (β : Measure B) [IsProbabilityMeasure β]
    (r : A → I → Nat) (hr : ∀ i, Measurable (fun a => r a i))
    (hinj : ∀ᵐ a ∂κ, Function.Injective (r a)) :
    (κ.prod (Measure.infinitePi (fun _ : Nat => β))).map
        (fun p => (p.1,fun i => p.2 (r p.1 i))) =
      κ.prod (Measure.infinitePi (fun _ : I => β)) := by
  apply map_fiberwise_same_law
  · exact measurable_reindex_product r hr
  · filter_upwards [hinj] with a ha
    exact iid_map_injective_read β ha

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

def samplePhysicalWordTape {B X : ℕ → Type*} (W : (j : ℕ) → B j × ℝ → X j)
    (p : ((j : ℕ) → B j) × (ℕ → ℝ)) (j : ℕ) : X j :=
  W j (p.1 j,p.2 j)

theorem samplePhysicalWordTape_measurable {B X : ℕ → Type*}
    [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableSpace (X j)]
    {W : (j : ℕ) → B j × ℝ → X j} (hW : ∀ j, Measurable (W j)) :
    Measurable (samplePhysicalWordTape W) :=
  Measurable.of_eval fun j => (hW j).comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

theorem samplePhysicalWordTape_exact {B X : ℕ → Type*}
    [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableEq (B j)]
    [∀ j, MeasurableSpace (X j)]
    (β : (j : ℕ) → Measure (B j)) [∀ j, IsProbabilityMeasure (β j)]
    (P : (j : ℕ) → B j → Measure (X j))
    {W : (j : ℕ) → B j × ℝ → X j} (hW : ∀ j, Measurable (W j))
    (hWlaw : ∀ j b, ConditionalRead.uniformReal.map (fun u => W j (b,u)) = P j b)
    (read : (j : ℕ) → X j → B j) (hr : ∀ j, Measurable (read j))
    (hRead : ∀ j b, ∀ᵐ x ∂P j b, read j x = b) :
    let D := (Measure.infinitePi β).prod
      (Measure.infinitePi (fun _ : ℕ => ConditionalRead.uniformReal))
    D.map (samplePhysicalWordTape W) =
      Measure.infinitePi (fun j => (β j).bind (P j)) ∧
      (∀ᵐ p ∂D, ∀ j, read j (samplePhysicalWordTape W p j) = p.1 j) := by
  let m := ConditionalRead.uniformReal
  let D := (Measure.infinitePi β).prod (Measure.infinitePi (fun _ : ℕ => m))
  let E := Measure.infinitePi (fun j => (β j).prod m)
  let Z := (zip : ((∀ j, B j) × (ℕ → ℝ)) → ((j : ℕ) → B j × ℝ))
  have hZ : Measurable Z := measurable_zip
  have hZLaw : D.map Z = E := infinitePi_map_zip β (fun _ => m)
  have hLocal (j : ℕ) : ((β j).prod m).map (W j) = (β j).bind (P j) :=
    map_product_of_fiber_law (β j) m (hW j) (P j) (hWlaw j)
  constructor
  · change D.map ((fun (q : (j : ℕ) → B j × ℝ) j => W j (q j)) ∘ Z) = _
    have hW' : Measurable (fun (q : (j : ℕ) → B j × ℝ) j => W j (q j)) :=
      Measurable.of_eval (fun j => (hW j).comp (measurable_pi_apply j))
    rw [← Measure.map_map hW' hZ,hZLaw]
    change (Measure.infinitePi (fun j => (β j).prod m)).map
      (fun (q : (j : ℕ) → B j × ℝ) j => W j (q j)) = _
    rw [Measure.infinitePi_map_pi _ hW]
    exact congrArg Measure.infinitePi (funext hLocal)
  · have hRaw (j : ℕ) : ∀ᵐ z ∂(β j).prod m, read j (W j z) = z.1 := by
      have hEvent : MeasurableSet {z : B j × ℝ | read j (W j z) = z.1} :=
        measurableSet_eq_fun ((hr j).comp (hW j)) measurable_fst
      rw [Measure.ae_prod_iff_ae_ae hEvent]
      filter_upwards with b
      refine ae_of_ae_map (p := fun x => read j x = b)
        ((hW j).comp measurable_prodMk_left).aemeasurable ?_
      change ∀ᵐ x ∂ConditionalRead.uniformReal.map (fun u => W j (b,u)), read j x = b
      rw [hWlaw j b]
      exact hRead j b
    have he (j : ℕ) : ∀ᵐ q ∂E, read j (W j (q j)) = (q j).1 := by
      refine ae_of_ae_map (p := fun q : B j × ℝ => read j (W j q) = q.1)
        (measurable_pi_apply (X := fun i => B i × ℝ) j).aemeasurable ?_
      change ∀ᵐ q ∂(Measure.infinitePi (fun j => (β j).prod m)).map (fun w => w j),
        read j (W j q) = q.1
      rw [Measure.infinitePi_map_eval]
      exact hRaw j
    refine ae_of_ae_map (p := fun q => ∀ j, read j (W j (q j)) = (q j).1) hZ.aemeasurable ?_
    rw [hZLaw]
    exact ae_all_iff.mpr he

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem map_schedule_zip_fresh_seed {A U : Type*} {D : ℕ → Type*}
    [MeasurableSpace A] [MeasurableSpace U] [∀ j, MeasurableSpace (D j)]
    (κ : Measure A) (ν : Measure U)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    (δ : (i : ℕ) → Measure (D i)) [∀ i, IsProbabilityMeasure (δ i)]
    {S : U → A × ((i : ℕ) → D i)} (hS : Measurable S)
    (hLaw : ν.map S = κ.prod (Measure.infinitePi δ)) :
    (ν.prod (Measure.infinitePi (fun _ : ℕ => ConditionalRead.uniformReal))).map
      (fun p => ((S p.1).1,zip (p.2,(S p.1).2))) =
        κ.prod (Measure.infinitePi (fun j => ConditionalRead.uniformReal.prod (δ j))) := by
  let V := ℕ → ℝ
  let E := (j : ℕ) → D j
  let M := Measure.infinitePi (fun _ : ℕ => ConditionalRead.uniformReal)
  let Z (z : (A × E) × V) : (A × V) × E := ((z.1.1,z.2),z.1.2)
  have hZ : Measurable Z := by fun_prop
  have hRotate : (((κ.prod (Measure.infinitePi δ)).prod M).map Z) =
      (κ.prod M).prod (Measure.infinitePi δ) := by
    apply Measure.ext_prod₃'
    intro s t u hs ht hu
    rw [Measure.map_apply hZ ((hs.prod ht).prod hu)]
    have hpre : Z ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ u) ×ˢ t := by
      ext z
      simp [Z,and_assoc,and_comm,and_left_comm]
    rw [hpre]
    simp only [Measure.prod_prod]
    ac_rfl
  let J : (A × V) × E ≃ᵐ A × (V × E) := MeasurableEquiv.prodAssoc
  let H := (zip : V × E → (j : ℕ) → ℝ × D j)
  have hH : Measurable H := measurable_zip
  change (ν.prod M).map (Prod.map id H ∘ J ∘ Z ∘ Prod.map S id) = _
  rw [← Measure.map_map (measurable_id.prodMap hH)
      (J.measurable.comp (hZ.comp (hS.prodMap measurable_id))),
    ← Measure.map_map J.measurable (hZ.comp (hS.prodMap measurable_id)),
    ← Measure.map_map hZ (hS.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hS measurable_id,Measure.map_id,hLaw,hRotate]
  have hJ : ((κ.prod M).prod (Measure.infinitePi δ)).map J =
      κ.prod (M.prod (Measure.infinitePi δ)) := Measure.prodAssoc_prod
  have hHmap : (M.prod (Measure.infinitePi δ)).map H =
      Measure.infinitePi (fun j => ConditionalRead.uniformReal.prod (δ j)) :=
    infinitePi_map_zip _ _
  rw [hJ,← Measure.map_prod_map _ _ measurable_id hH,Measure.map_id,hHmap]

set_option maxHeartbeats 900000 in

theorem physical_pair_from_causal_label_schedule {A C : Type*} {B X D : ℕ → Type*}
    [MeasurableSpace A] [MeasurableSpace C]
    [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableEq (B j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (D j)] [Nonempty (∀ j, D j)]
    (κ : Measure A) (τ : Measure C) [IsProbabilityMeasure κ] [IsProbabilityMeasure τ]
    (β : (j : ℕ) → Measure (B j)) [∀ j, IsProbabilityMeasure (β j)]
    (δ : (j : ℕ) → Measure (D j)) [∀ j, IsProbabilityMeasure (δ j)]
    (P : (j : ℕ) → B j → Measure (X j)) [∀ j b, IsProbabilityMeasure (P j b)]
    {schedule : (∀ j, B j) → A × (∀ j, D j)} (hSchedule : Measurable schedule)
    (hScheduleLaw : (Measure.infinitePi β).map schedule =
      κ.prod (Measure.infinitePi δ))
    {old : A × (∀ j, D j) → (∀ j, B j)} {new : A → (∀ j, B j)} {spare : A → C}
    (hOld : Measurable old) (hNew : Measurable new) (hSpare : Measurable spare)
    (hRecover : ∀ b, old (schedule b) = b)
    (hCausal : ∀ a j d d', (∀ i < j, d i = d' i) → old (a,d) j = old (a,d') j)
    (hNewLaw : κ.map (fun a => (new a,spare a)) = (Measure.infinitePi β).prod τ)
    (read : (j : ℕ) → X j → B j) (hr : ∀ j, Measurable (read j))
    (hRead : ∀ j b, ∀ᵐ x ∂P j b, read j x = b)
    (W : (j : ℕ) → B j × ℝ → X j) (hW : ∀ j, Measurable (W j))
    (hWlaw : ∀ j b, ConditionalRead.uniformReal.map (fun u => W j (b,u)) = P j b)
    (T : (j : ℕ) → (B j × B j) × (X j × D j) → X j) (hT : ∀ j, Measurable (T j))
    (hTlaw : ∀ j b c, ((P j b).prod (δ j)).map (fun z => T j ((b,c),z)) = P j c) :
    let F (x : ∀ j, X j) :=
      let w := fun j => read j (x j)
      let z := schedule w
      ((fun j => T j ((w j,new z.1 j),(x j,z.2 j))),spare z.1)
    Measurable F ∧
      (Measure.infinitePi (fun j => (β j).bind (P j))).map F =
        (Measure.infinitePi (fun j => (β j).bind (P j))).prod τ := by
  let U := (j : ℕ) → B j
  let Y := (j : ℕ) → X j
  let m := ConditionalRead.uniformReal
  let M := Measure.infinitePi (fun _ : ℕ => m)
  let B₀ := Measure.infinitePi β
  let E := Measure.infinitePi (fun j => m.prod (δ j))
  let P₀ := Measure.infinitePi (fun j => (β j).bind (P j))
  let W₀ := samplePhysicalWordTape W
  have hW₀ : Measurable W₀ := samplePhysicalWordTape_measurable hW
  obtain ⟨hW₀Map,hW₀Read⟩ := samplePhysicalWordTape_exact β P hW hWlaw read hr hRead
  let readW (x : Y) : U := fun j => read j (x j)
  let F (x : Y) : Y × C :=
    let w := readW x
    let z := schedule w
    ((fun j => T j ((w j,new z.1 j),(x j,z.2 j))),spare z.1)
  have hReadW : Measurable readW := Measurable.of_eval fun j => (hr j).comp (measurable_pi_apply j)
  have hReadS : Measurable (schedule ∘ readW) := hSchedule.comp hReadW
  have hF : Measurable F := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      exact (hT j).comp (((measurable_pi_apply j).comp hReadW).prodMk
        ((measurable_pi_apply j).comp (hNew.comp hReadS.fst)) |>.prodMk
        ((measurable_pi_apply j).prodMk ((measurable_pi_apply j).comp hReadS.snd)))
    · exact hSpare.comp hReadS.fst
  refine ⟨hF,?_⟩
  obtain ⟨H,hH,hHform,hHlaw⟩ :=
    causal_word_replay_law P δ hOld hNew hCausal W hW hWlaw T hT hTlaw
  let V (p : U × (ℕ → ℝ)) := ((schedule p.1).1,zip (p.2,(schedule p.1).2))
  have hV : Measurable V := (hSchedule.comp measurable_fst).fst.prodMk
    (measurable_zip.comp (measurable_snd.prodMk (hSchedule.comp measurable_fst).snd))
  have hVLaw : (B₀.prod M).map V = κ.prod E :=
    map_schedule_zip_fresh_seed κ B₀ δ hSchedule hScheduleLaw
  let G (p : A × ((j : ℕ) → ℝ × D j)) := (H p,spare p.1)
  have hG : Measurable G := hH.prodMk (hSpare.comp measurable_fst)
  have hSame : F ∘ W₀ =ᵐ[B₀.prod M] G ∘ V := by
    filter_upwards [hW₀Read] with p hp
    have hp' : readW (W₀ p) = p.1 := funext hp
    change ((fun j => T j (((readW (W₀ p)) j,new (schedule (readW (W₀ p))).1 j),
        (W₀ p j,(schedule (readW (W₀ p))).2 j))),
          spare (schedule (readW (W₀ p))).1) =
      (H ((schedule p.1).1,zip (p.2,(schedule p.1).2)),spare (schedule p.1).1)
    rw [hp']
    apply Prod.ext
    · funext j
      have hw := hHform (schedule p.1).1 (zip (p.2,(schedule p.1).2)) j
      change H ((schedule p.1).1,zip (p.2,(schedule p.1).2)) j =
        T j ((old (schedule p.1) j,new (schedule p.1).1 j),
          (W j (old (schedule p.1) j,p.2 j),(schedule p.1).2 j)) at hw
      rw [hRecover] at hw
      exact hw.symm
    · rfl
  let K (b : U) := Measure.infinitePi (fun j => P j (b j))
  have hKlaw (b : U) : M.map (fun v => W₀ (b,v)) = K b := by
    change (Measure.infinitePi (fun _ : ℕ => m)).map (fun v j => W j (b j,v j)) = _
    have hB (j : ℕ) : Measurable (fun u : ℝ => W j (b j,u)) :=
      (hW j).comp measurable_prodMk_left
    rw [Measure.infinitePi_map_pi _ hB]
    exact congrArg Measure.infinitePi (funext fun j => hWlaw j (b j))
  have hK : Measurable K := by
    have he : K = fun b => ((M.map (Prod.mk b)).map W₀) := by
      funext b
      rw [Measure.map_map hW₀ measurable_prodMk_left]
      exact (hKlaw b).symm
    rw [he]
    exact (Measure.measurable_map _ hW₀).comp Measurable.map_prodMk_left
  have hMix : B₀.bind K = P₀ :=
    (map_product_of_fiber_law B₀ M hW₀ K hKlaw).symm.trans hW₀Map
  have hExact : (κ.prod E).map G = (B₀.bind K).prod τ :=
    map_physical_label_kernel_and_spare κ E B₀ τ hH hNew hSpare K hK hNewLaw hHlaw
  change P₀.map F = P₀.prod τ
  have hW₀Map' : (B₀.prod M).map W₀ = P₀ := hW₀Map
  calc
    _ = ((B₀.prod M).map W₀).map F := by rw [hW₀Map']
    _ = _ := by
      rw [Measure.map_map hF hW₀,Measure.map_congr hSame,
        ← Measure.map_map hG hV,hVLaw,hExact,hMix]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 900000 in
theorem causal_word_step_respects_relation {A : Type*} {B X D : ℕ → Type*}
    [MeasurableSpace A] [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableSpace (X j)]
    [∀ j, MeasurableSpace (D j)] [Nonempty (∀ j, D j)]
    (κ : Measure A) (δ : (j : ℕ) → Measure (D j))
    [IsProbabilityMeasure κ] [∀ j, IsProbabilityMeasure (δ j)]
    (P : (j : ℕ) → B j → Measure (X j)) [∀ j b, IsProbabilityMeasure (P j b)]
    {old : A × (∀ j, D j) → (∀ j, B j)} {new : A → (∀ j, B j)}
    (hOld : Measurable old) (hNew : Measurable new)
    (hCausal : ∀ a j d d', (∀ i < j, d i = d' i) → old (a,d) j = old (a,d') j)
    (W : (j : ℕ) → B j × ℝ → X j) (hW : ∀ j, Measurable (W j))
    (hWlaw : ∀ j b, ConditionalRead.uniformReal.map (fun u => W j (b,u)) = P j b)
    (T : (j : ℕ) → (B j × B j) × (X j × D j) → X j) (hT : ∀ j, Measurable (T j))
    (L : (j : ℕ) → Set (B j × B j)) (hL : ∀ j, MeasurableSet (L j))
    (R : (j : ℕ) → Set (X j × X j)) (hR : ∀ j, MeasurableSet (R j))
    (hLocal : ∀ j b c, (b,c) ∈ L j →
      ∀ᵐ z ∂(P j b).prod (δ j), (z.1,T j ((b,c),z)) ∈ R j) :
    ∀ᵐ p ∂κ.prod (Measure.infinitePi (fun j => ConditionalRead.uniformReal.prod (δ j))),
      ∀ j, let b := old (p.1,fun k => (p.2 k).2) j
           let c := new p.1 j
           let x := W j (b,(p.2 j).1)
           (b,c) ∈ L j → (x,T j ((b,c),(x,(p.2 j).2))) ∈ R j := by
  let Y (j : ℕ) := ℝ × D j
  let m := ConditionalRead.uniformReal
  let μ (j : ℕ) := m.prod (δ j)
  let g (w : ∀ j, Y j) (i : ℕ) := (w i).2
  have hg : Measurable g := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  let lab (j : ℕ) (p : A × (∀ j, Y j)) := (old (p.1,g p.2) j,new p.1 j)
  let x (j : ℕ) (p : A × (∀ j, Y j)) := W j ((lab j p).1,(p.2 j).1)
  let out (j : ℕ) (p : A × (∀ j, Y j)) := (x j p,T j (lab j p,(x j p,(p.2 j).2)))
  have hlab (j : ℕ) : Measurable (lab j) :=
    ((measurable_pi_apply j).comp (hOld.comp
      (measurable_fst.prodMk (hg.comp measurable_snd)))).prodMk
        ((measurable_pi_apply j).comp (hNew.comp measurable_fst))
  have hV (j : ℕ) : Measurable (fun p : A × (∀ j, Y j) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hx (j : ℕ) : Measurable (x j) := (hW j).comp ((hlab j).fst.prodMk (hV j).fst)
  have hout (j : ℕ) : Measurable (out j) := (hx j).prodMk
    ((hT j).comp ((hlab j).prodMk ((hx j).prodMk (hV j).snd)))
  let good (j : ℕ) := {p : A × (∀ i, Y i) | lab j p ∈ L j → out j p ∈ R j}
  have hGood (j : ℕ) : MeasurableSet (good j) := by
    have he : good j = (lab j ⁻¹' L j)ᶜ ∪ out j ⁻¹' R j := by
      ext z
      simp [good,imp_iff_not_or]
    rw [he]
    exact ((hlab j) (hL j)).compl.union ((hout j) (hR j))
  change ∀ᵐ p ∂κ.prod (Measure.infinitePi μ), ∀ j, p ∈ good j
  apply ae_all_iff.mpr
  intro j
  have hEvent : MeasurableSet {p : A × (∀ i, Y i) | p ∈ good j} := hGood j
  rw [Measure.ae_prod_iff_ae_ae hEvent]
  filter_upwards with a
  let U := (j : ℕ) → Y j
  let J (z : Y j × Other j Y) : U := joinAt j z
  have hJ : Measurable J := measurable_joinAt j
  have hJm : (((μ j).prod (otherLaw μ j)).map J) = Measure.infinitePi μ := joinAt_map μ j
  rw [← hJm,ae_map_iff hJ.aemeasurable (measurable_prodMk_left (hGood j))]
  have he : MeasurableSet {z : Y j × Other j Y | (a,J z) ∈ good j} :=
    (measurable_const.prodMk hJ) (hGood j)
  rw [Measure.ae_prod_iff_ae_ae he,Measure.ae_ae_comm he]
  filter_upwards with w
  let base : U := fun i => (0,(Classical.choice (inferInstance : Nonempty (∀ j, D j))) i)
  let b := old (a,g (J (base j,w))) j
  let c := new a j
  have hOldConst (z : Y j) : (lab j (a,J (z,w))).1 = b := by
    change old (a,g (joinAt j (z,w))) j = b
    apply hCausal a j
    intro i hi
    have hne : i ≠ j := ne_of_lt hi
    change (joinAt j (z,w) i).2 = (joinAt j (base j,w) i).2
    rw [joinAt_other j i _ hne,joinAt_other j i _ hne]
  have hLabConst (z : Y j) : lab j (a,J (z,w)) = (b,c) :=
    Prod.ext (hOldConst z) rfl
  let S : Y j → X j × D j := Prod.map (fun u => W j (b,u)) id
  have hWr : Measurable (fun u : ℝ => W j (b,u)) := (hW j).comp measurable_prodMk_left
  have hS : Measurable S := hWr.prodMap measurable_id
  have hSM : (μ j).map S = (P j b).prod (δ j) := by
    change (m.prod (δ j)).map (Prod.map (fun u => W j (b,u)) id) = _
    rw [← Measure.map_prod_map _ _ hWr measurable_id,hWlaw,Measure.map_id]
  by_cases hl : (b,c) ∈ L j
  · have hAE : ∀ᵐ z ∂μ j, ((S z).1,T j ((b,c),S z)) ∈ R j := by
      refine ae_of_ae_map (p := fun z : X j × D j =>
        (z.1,T j ((b,c),z)) ∈ R j) hS.aemeasurable ?_
      rw [hSM]
      exact hLocal j b c hl
    filter_upwards [hAE] with z hz
    intro _
    change out j (a,J (z,w)) ∈ R j
    have hOut : out j (a,J (z,w)) = ((S z).1,T j ((b,c),S z)) := by
      unfold out x
      rw [hLabConst]
      change (W j (b,(joinAt j (z,w) j).1),
        T j ((b,c),(W j (b,(joinAt j (z,w) j).1),(joinAt j (z,w) j).2))) = _
      rw [joinAt_self]
      cases z
      rfl
    rwa [hOut]
  · filter_upwards with z
    intro hz
    exfalso
    apply hl
    have h : lab j (a,J (z,w)) ∈ L j := hz
    rwa [hLabConst] at h

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1100000 in
theorem physical_pair_has_eventual_relation {A : Type*} {B X D : ℕ → Type*}
    [MeasurableSpace A] [∀ j, MeasurableSpace (B j)] [∀ j, MeasurableEq (B j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (D j)] [Nonempty (∀ j, D j)]
    (κ : Measure A) [IsProbabilityMeasure κ]
    (β : (j : ℕ) → Measure (B j)) [∀ j, IsProbabilityMeasure (β j)]
    (δ : (j : ℕ) → Measure (D j)) [∀ j, IsProbabilityMeasure (δ j)]
    (P : (j : ℕ) → B j → Measure (X j)) [∀ j b, IsProbabilityMeasure (P j b)]
    {schedule : (∀ j, B j) → A × (∀ j, D j)} (hSchedule : Measurable schedule)
    (hScheduleLaw : (Measure.infinitePi β).map schedule =
      κ.prod (Measure.infinitePi δ))
    {old : A × (∀ j, D j) → (∀ j, B j)} {new : A → (∀ j, B j)}
    (hOld : Measurable old) (hNew : Measurable new)
    (hRecover : ∀ b, old (schedule b) = b)
    (hCausal : ∀ a j d d', (∀ i < j, d i = d' i) → old (a,d) j = old (a,d') j)
    (read : (j : ℕ) → X j → B j) (hr : ∀ j, Measurable (read j))
    (hRead : ∀ j b, ∀ᵐ x ∂P j b, read j x = b)
    (W : (j : ℕ) → B j × ℝ → X j) (hW : ∀ j, Measurable (W j))
    (hWlaw : ∀ j b, ConditionalRead.uniformReal.map (fun u => W j (b,u)) = P j b)
    (T : (j : ℕ) → (B j × B j) × (X j × D j) → X j) (hT : ∀ j, Measurable (T j))
    (L : (j : ℕ) → Set (B j × B j)) (hL : ∀ j, MeasurableSet (L j))
    (R : (j : ℕ) → Set (X j × X j)) (hR : ∀ j, MeasurableSet (R j))
    (hLocal : ∀ j b c, (b,c) ∈ L j →
      ∀ᵐ z ∂(P j b).prod (δ j), (z.1,T j ((b,c),z)) ∈ R j)
    (hLabelOrder : ∀ᵐ b ∂Measure.infinitePi β, ∀ᶠ j in atTop, (b j,new (schedule b).1 j) ∈ L j) :
    ∀ᵐ x ∂Measure.infinitePi (fun j => (β j).bind (P j)),
      ∀ᶠ j in atTop,
        let w := fun j => read j (x j)
        let z := schedule w
        (x j,T j ((w j,new z.1 j),(x j,z.2 j))) ∈ R j := by
  let U := (j : ℕ) → B j
  let Y := (j : ℕ) → X j
  let m := ConditionalRead.uniformReal
  let M := Measure.infinitePi (fun _ : ℕ => m)
  let B₀ := Measure.infinitePi β
  let E := Measure.infinitePi (fun j => m.prod (δ j))
  let P₀ := Measure.infinitePi (fun j => (β j).bind (P j))
  let W₀ := samplePhysicalWordTape W
  have hW₀ : Measurable W₀ := samplePhysicalWordTape_measurable hW
  obtain ⟨hW₀Map,hW₀Read⟩ := samplePhysicalWordTape_exact β P hW hWlaw read hr hRead
  have hW₀Map' : (B₀.prod M).map W₀ = P₀ := hW₀Map
  let readW (x : Y) : U := fun j => read j (x j)
  have hReadW : Measurable readW := Measurable.of_eval fun j => (hr j).comp (measurable_pi_apply j)
  have hReadS : Measurable (schedule ∘ readW) := hSchedule.comp hReadW
  let Label (j : ℕ) (x : Y) := (readW x j,new (schedule (readW x)).1 j)
  let Pair (j : ℕ) (x : Y) := (x j,T j (Label j x,(x j,(schedule (readW x)).2 j)))
  have hLabel (j : ℕ) : Measurable (Label j) :=
    ((measurable_pi_apply j).comp hReadW).prodMk
      ((measurable_pi_apply j).comp (hNew.comp hReadS.fst))
  have hPair (j : ℕ) : Measurable (Pair j) := (measurable_pi_apply j).prodMk
    ((hT j).comp ((hLabel j).prodMk
      ((measurable_pi_apply j).prodMk ((measurable_pi_apply j).comp hReadS.snd))))
  let V (p : U × (ℕ → ℝ)) := ((schedule p.1).1,zip (p.2,(schedule p.1).2))
  have hV : Measurable V := (hSchedule.comp measurable_fst).fst.prodMk
    (measurable_zip.comp (measurable_snd.prodMk (hSchedule.comp measurable_fst).snd))
  have hVLaw : (B₀.prod M).map V = κ.prod E :=
    map_schedule_zip_fresh_seed κ B₀ δ hSchedule hScheduleLaw
  have hC : ∀ᵐ p ∂(B₀.prod M).map V, ∀ j,
      let b := old (p.1,fun k => (p.2 k).2) j
      let c := new p.1 j
      let x := W j (b,(p.2 j).1)
      (b,c) ∈ L j → (x,T j ((b,c),(x,(p.2 j).2))) ∈ R j := by
    rw [hVLaw]
    exact causal_word_step_respects_relation κ δ P hOld hNew hCausal W hW hWlaw T hT L hL R hR hLocal
  have hModel := ae_of_ae_map hV.aemeasurable hC
  have hGoodMap : ∀ᵐ p ∂B₀.prod M,
      ∀ j, Label j (W₀ p) ∈ L j → Pair j (W₀ p) ∈ R j := by
    filter_upwards [hModel,hW₀Read] with p hModel₁ hp
    have hp' : readW (W₀ p) = p.1 := funext hp
    intro j
    have hh := hModel₁ j
    change (old (schedule p.1) j,new (schedule p.1).1 j) ∈ L j →
      (W j (old (schedule p.1) j,p.2 j),
        T j ((old (schedule p.1) j,new (schedule p.1).1 j),
          (W j (old (schedule p.1) j,p.2 j),(schedule p.1).2 j))) ∈ R j at hh
    rw [hRecover] at hh
    change (readW (W₀ p) j,new (schedule (readW (W₀ p))).1 j) ∈ L j →
      (W₀ p j,T j ((readW (W₀ p) j,new (schedule (readW (W₀ p))).1 j),
        (W₀ p j,(schedule (readW (W₀ p))).2 j))) ∈ R j
    rw [hp']
    exact hh
  have hM : MeasurableSet {x : Y | ∀ j, Label j x ∈ L j → Pair j x ∈ R j} := by
    have he : {x : Y | ∀ j, Label j x ∈ L j → Pair j x ∈ R j} =
        ⋂ j : ℕ, (Label j ⁻¹' L j)ᶜ ∪ Pair j ⁻¹' R j := by
      ext x
      simp [imp_iff_not_or]
    rw [he]
    exact MeasurableSet.iInter fun j => ((hLabel j) (hL j)).compl.union ((hPair j) (hR j))
  have hGood : ∀ᵐ x ∂P₀, ∀ j, Label j x ∈ L j → Pair j x ∈ R j := by
    rw [← hW₀Map',ae_map_iff hW₀.aemeasurable hM]
    exact hGoodMap
  have hReadMap : P₀.map readW = B₀ := by
    have hAE : readW ∘ W₀ =ᵐ[B₀.prod M] Prod.fst := hW₀Read.mono fun _ h => funext h
    rw [← hW₀Map',Measure.map_map hReadW hW₀,Measure.map_congr hAE]
    exact measurePreserving_fst.map_eq
  have hEventually : ∀ᵐ x ∂P₀, ∀ᶠ j in atTop, Label j x ∈ L j := by
    refine ae_of_ae_map
      (p := fun b : U => ∀ᶠ j in atTop, (b j,new (schedule b).1 j) ∈ L j)
      hReadW.aemeasurable ?_
    rw [hReadMap]
    exact hLabelOrder
  filter_upwards [hGood,hEventually] with x hx hxe
  exact hxe.mono fun j hj => hx j hj

end InvariantsUniversality.Transport.ProductMonge

namespace InvariantsUniversality.Transport.ProductMonge

def splitChain (n : Nat) (w : Fin (n+1) × Bool) : Sum (Fin (n+2)) (Fin n) :=
  match w.2 with
  | false => .inl ⟨w.1.val,by have := w.1.isLt; omega⟩
  | true => if h : w.1.val < n then .inr ⟨w.1.val,h⟩ else .inl ⟨n+1,by omega⟩

def joinChain (n : Nat) (w : Sum (Fin (n+2)) (Fin n)) : Fin (n+1) × Bool :=
  match w with
  | .inl k => if h : k.val < n+1 then (⟨k.val,h⟩,false) else (Fin.last n,true)
  | .inr k => (⟨k.val,by have := k.isLt; omega⟩,true)

theorem joinChain_splitChain (n : Nat) (w : Fin (n+1) × Bool) :
    joinChain n (splitChain n w) = w := by
  rcases w with ⟨k,b⟩
  cases b with
  | false => simp [splitChain,joinChain,k.isLt]
  | true =>
    by_cases h : k.val < n
    · simp [splitChain,joinChain,h]
    · have h' : Fin.last n = k := Fin.ext (by simp; have := k.isLt; omega)
      simp [splitChain,joinChain,h,h']

theorem splitChain_joinChain (n : Nat) (w : Sum (Fin (n+2)) (Fin n)) :
    splitChain n (joinChain n w) = w := by
  cases w with
  | inl k =>
    by_cases h : k.val < n+1
    · simp [joinChain,splitChain,h]
    · have h' : (⟨n+1,by omega⟩ : Fin (n+2)) = k :=
        Fin.ext (by simp; have := k.isLt; omega)
      simp [joinChain,splitChain,h,h']
  | inr k =>
    simp [joinChain,splitChain,k.isLt]

def splitChainEquiv (n : Nat) :
    Fin (n+1) × Bool ≃ Sum (Fin (n+2)) (Fin n) where
  toFun := splitChain n
  invFun := joinChain n
  left_inv := joinChain_splitChain n
  right_inv := splitChain_joinChain n

def bitRank (b : Bool) : Nat := if b then 1 else 0

theorem joinChain_left_rank (n : Nat) (k : Fin (n+2)) :
    (joinChain n (.inl k)).1.val + bitRank (joinChain n (.inl k)).2 = k.val := by
  by_cases h : k.val < n+1
  · simp [joinChain,bitRank,h]
  · simp [joinChain,bitRank,h]
    have := k.isLt
    omega

theorem joinChain_right_rank (n : Nat) (k : Fin n) :
    (joinChain n (.inr k)).1.val + bitRank (joinChain n (.inr k)).2 = k.val+1 := by
  simp [joinChain,bitRank]

theorem joinChain_left_mono (n : Nat) {a b : Fin (n+2)} (h : a ≤ b) :
    (joinChain n (.inl a)).1 ≤ (joinChain n (.inl b)).1 ∧
      bitRank (joinChain n (.inl a)).2 ≤ bitRank (joinChain n (.inl b)).2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hab : a.val ≤ b.val := h
  by_cases ha' : a.val < n+1
  · by_cases hb' : b.val < n+1
    · simpa [joinChain,bitRank,ha',hb'] using hab
    · constructor
      · have hAn : a.val ≤ n := by omega
        simp only [joinChain,dite_eq_left ha',dite_eq_right hb']
        exact hAn
      · simp [joinChain,bitRank,ha',hb']
  · have hb' : ¬b.val < n+1 := by omega
    simp [joinChain,bitRank,ha',hb']

theorem joinChain_right_mono (n : Nat) {a b : Fin n} (h : a ≤ b) :
    (joinChain n (.inr a)).1 ≤ (joinChain n (.inr b)).1 ∧
      bitRank (joinChain n (.inr a)).2 ≤ bitRank (joinChain n (.inr b)).2 := by
  exact ⟨h,Nat.le_refl _⟩

end InvariantsUniversality.Transport.ProductMonge

namespace InvariantsUniversality.Transport.ProductMonge

@[expose] def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Cube n × Bool

@[expose] def cubeWeight : (n : Nat) → Cube n → Nat
  | 0,_ => 0
  | n+1,w => cubeWeight n w.1 + bitRank w.2

@[expose] def cubeLE : (n : Nat) → Cube n → Cube n → Prop
  | 0,_,_ => True
  | n+1,u,v => cubeLE n u.1 v.1 ∧ bitRank u.2 ≤ bitRank v.2

@[expose] def bigSize : Nat → Nat
  | 0 => 0
  | n+1 => n+2

@[expose] def smallSize (s : Nat) := s-1

@[expose] def splitBySize : (s : Nat) → Fin s × Bool ≃ (Fin (bigSize s) ⊕ Fin (smallSize s))
  | 0 => {
      toFun := fun w => Fin.elim0 w.1
      invFun := fun w => match w with
        | .inl k => Fin.elim0 k
        | .inr k => Fin.elim0 k
      left_inv := fun w => Fin.elim0 w.1
      right_inv := fun w => match w with
        | .inl k => Fin.elim0 k
        | .inr k => Fin.elim0 k }
  | n+1 => splitChainEquiv n

@[expose] def bigDecode (s : Nat) (k : Fin (bigSize s)) : Fin s × Bool :=
  (splitBySize s).symm (.inl k)

@[expose] def smallDecode (s : Nat) (k : Fin (smallSize s)) : Fin s × Bool :=
  (splitBySize s).symm (.inr k)

theorem rank_bigDecode (s : Nat) (k : Fin (bigSize s)) :
    (bigDecode s k).1.val + bitRank (bigDecode s k).2 = k.val := by
  cases s with
  | zero => exact Fin.elim0 k
  | succ s => exact joinChain_left_rank s k

theorem rank_smallDecode (s : Nat) (k : Fin (smallSize s)) :
    (smallDecode s k).1.val + bitRank (smallDecode s k).2 = k.val+1 := by
  cases s with
  | zero => exact Fin.elim0 k
  | succ s => exact joinChain_right_rank s k

theorem mono_bigDecode (s : Nat) {a b : Fin (bigSize s)} (h : a ≤ b) :
    (bigDecode s a).1 ≤ (bigDecode s b).1 ∧
      bitRank (bigDecode s a).2 ≤ bitRank (bigDecode s b).2 := by
  cases s with
  | zero => exact Fin.elim0 a
  | succ s => exact joinChain_left_mono s h

theorem mono_smallDecode (s : Nat) {a b : Fin (smallSize s)} (h : a ≤ b) :
    (smallDecode s a).1 ≤ (smallDecode s b).1 ∧
      bitRank (smallDecode s a).2 ≤ bitRank (smallDecode s b).2 := by
  cases s with
  | zero => exact Fin.elim0 a
  | succ s => exact joinChain_right_mono s h

structure CubeChains (n : Nat) where
  Tag : Type
  size : Tag → Nat
  start : Tag → Nat
  code : (Σ c : Tag, Fin (size c)) ≃ Cube n
  symmetric : ∀ c, 0 < size c → 2 * start c + size c = n+1
  rank : ∀ c k, cubeWeight n (code ⟨c,k⟩) = start c + k.val
  mono : ∀ (c : Tag) {a b : Fin (size c)}, a ≤ b →
    cubeLE n (code ⟨c,a⟩) (code ⟨c,b⟩)

def zeroChains : CubeChains 0 where
  Tag := Unit
  size := fun _ => 1
  start := fun _ => 0
  code := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨(),⟨0,by decide⟩⟩
    left_inv := by
      rintro ⟨⟨⟩,j⟩
      have hj : (⟨0,by decide⟩ : Fin 1) = j := by
        apply Fin.ext
        have := j.isLt
        omega
      exact congrArg (fun k : Fin 1 => (⟨(),k⟩ : Σ _ : Unit, Fin 1)) hj
    right_inv := fun u => by cases u; rfl }
  symmetric := by intro _ _; rfl
  rank := by intro _ _; simp [cubeWeight]
  mono := by intro _ _ _ _; exact True.intro

@[expose] def nextSize {n : Nat} (C : CubeChains n) : (C.Tag ⊕ C.Tag) → Nat :=
  Sum.elim (bigSize ∘ C.size) (smallSize ∘ C.size)

@[expose] def nextStart {n : Nat} (C : CubeChains n) : (C.Tag ⊕ C.Tag) → Nat :=
  Sum.elim C.start (fun c => C.start c+1)

@[expose] def nextIndex {n : Nat} (C : CubeChains n) :
    (Σ c : C.Tag, Fin (C.size c)) × Bool ≃ Σ w : C.Tag ⊕ C.Tag, Fin (nextSize C w) :=
  (Equiv.sigmaProdDistrib (fun c : C.Tag => Fin (C.size c)) Bool).trans
    ((Equiv.sigmaCongrRight fun c : C.Tag => splitBySize (C.size c)).trans
    ((Equiv.sigmaSumDistrib (fun c => Fin (bigSize (C.size c)))
      (fun c => Fin (smallSize (C.size c)))).trans
      (Equiv.sumSigmaDistrib (fun c => Fin (nextSize C c))).symm))

@[expose] def nextCode {n : Nat} (C : CubeChains n) :
    (Σ w : C.Tag ⊕ C.Tag, Fin (nextSize C w)) ≃ Cube (n+1) :=
  (nextIndex C).symm.trans (Equiv.prodCongr C.code (Equiv.refl Bool))

theorem nextCode_big {n : Nat} (C : CubeChains n) (c : C.Tag) (k : Fin (bigSize (C.size c))) :
    nextCode C ⟨.inl c,k⟩ =
      (C.code ⟨c,(bigDecode (C.size c) k).1⟩,(bigDecode (C.size c) k).2) :=
  rfl

theorem nextCode_small {n : Nat} (C : CubeChains n) (c : C.Tag)
    (k : Fin (smallSize (C.size c))) :
    nextCode C ⟨.inr c,k⟩ =
      (C.code ⟨c,(smallDecode (C.size c) k).1⟩,(smallDecode (C.size c) k).2) :=
  rfl

def growChains {n : Nat} (C : CubeChains n) : CubeChains (n+1) where
  Tag := C.Tag ⊕ C.Tag
  size := nextSize C
  start := nextStart C
  code := nextCode C
  symmetric := by
    rintro (c|c) h
    · change 0 < bigSize (C.size c) at h
      have hp : 0 < C.size c := by
        cases hc : C.size c with
        | zero => simp [hc,bigSize] at h
        | succ s => omega
      have ha := C.symmetric c hp
      change 2 * C.start c + bigSize (C.size c) = n+1+1
      cases hc : C.size c with
      | zero => omega
      | succ s =>
        change 2 * C.start c + (s+2) = n+1+1
        omega
    · change 0 < smallSize (C.size c) at h
      have h' : 0 < C.size c-1 := h
      have hp : 0 < C.size c := by omega
      have ha := C.symmetric c hp
      change 2 * (C.start c+1) + (C.size c-1) = n+1+1
      omega
  rank := by
    rintro (c|c) k
    · change Fin (bigSize (C.size c)) at k
      change cubeWeight n (C.code ⟨c,(bigDecode (C.size c) k).1⟩) +
        bitRank (bigDecode (C.size c) k).2 = C.start c+k.val
      rw [C.rank,Nat.add_assoc,rank_bigDecode]
    · change Fin (smallSize (C.size c)) at k
      change cubeWeight n (C.code ⟨c,(smallDecode (C.size c) k).1⟩) +
        bitRank (smallDecode (C.size c) k).2 = (C.start c+1)+k.val
      rw [C.rank,Nat.add_assoc,rank_smallDecode]
      omega
  mono := by
    rintro (c|c) a b h
    · rw [nextCode_big C c a,nextCode_big C c b]
      have hm := mono_bigDecode (C.size c) h
      exact ⟨C.mono c hm.1,hm.2⟩
    · rw [nextCode_small C c a,nextCode_small C c b]
      have hm := mono_smallDecode (C.size c) h
      exact ⟨C.mono c hm.1,hm.2⟩

def cubeChains : (n : Nat) → CubeChains n
  | 0 => zeroChains
  | n+1 => growChains (cubeChains n)

@[expose] def cubeWords : (n : Nat) → Cube n ≃ (Fin n → Bool)
  | 0 => {
      toFun := fun _ j => Fin.elim0 j
      invFun := fun _ => ()
      left_inv := fun u => by cases u; rfl
      right_inv := fun w => by funext j; exact Fin.elim0 j }
  | n+1 =>
      (Equiv.prodCongr (cubeWords n) (Equiv.refl Bool)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)))

theorem cubeWords_succ (n : Nat) (w : Cube (n+1)) :
    cubeWords (n+1) w = Fin.snoc (cubeWords n w.1) w.2 := rfl

theorem cubeLE_iff_words (n : Nat) (u v : Cube n) :
    cubeLE n u v ↔ ∀ j, bitRank (cubeWords n u j) ≤ bitRank (cubeWords n v j) := by
  induction n with
  | zero =>
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; exact True.intro
  | succ n ih =>
    change (cubeLE n u.1 v.1 ∧ bitRank u.2 ≤ bitRank v.2) ↔ _
    rw [ih, cubeWords_succ, cubeWords_succ]
    constructor
    · intro h j
      induction j using Fin.lastCases with
      | cast j => simpa [Fin.snoc_castSucc] using h.1 j
      | last => simpa [Fin.snoc_last] using h.2
    · intro h
      exact ⟨fun j => by simpa [Fin.snoc_castSucc] using h j.castSucc,
        by simpa [Fin.snoc_last] using h (Fin.last n)⟩

theorem cubeWeight_eq_wordSum (n : Nat) (w : Cube n) :
    cubeWeight n w = ∑ j, bitRank (cubeWords n w j) := by
  induction n with
  | zero => simp [cubeWeight]
  | succ n ih =>
    change cubeWeight n w.1 + bitRank w.2 = _
    rw [cubeWords_succ,Fin.sum_univ_castSucc,ih]
    simp [Fin.snoc_castSucc,Fin.snoc_last]

structure BooleanChains (n : Nat) where
  Tag : Type
  size : Tag → Nat
  start : Tag → Nat
  code : (Σ c : Tag, Fin (size c)) ≃ (Fin n → Bool)
  symmetric : ∀ c, 0 < size c → 2 * start c + size c = n+1
  rank : ∀ c k, (∑ j, bitRank (code ⟨c,k⟩ j)) = start c + k.val
  mono : ∀ (c : Tag) {a b : Fin (size c)}, a ≤ b →
        ∀ j, bitRank (code ⟨c,a⟩ j) ≤ bitRank (code ⟨c,b⟩ j)

def booleanSymmetricChains (n : Nat) : BooleanChains n :=
  let C := cubeChains n
  ⟨C.Tag, C.size, C.start, C.code.trans (cubeWords n), C.symmetric,
    (fun c k => (cubeWeight_eq_wordSum n (C.code ⟨c,k⟩)).symm.trans (C.rank c k)),
    (fun c _ _ h => (cubeLE_iff_words n _ _).mp (C.mono c h))⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical

namespace InvariantsUniversality.Transport.ProductMonge

abbrev Center (n : Nat) := {w : Fin n → Bool // (∑ j, bitRank (w j)) = n/2}

def centerIndex {n : Nat} (C : BooleanChains n)
    (c : {d : C.Tag // 0 < C.size d}) : Fin (C.size c.1) := by
  have H := C.symmetric c.1 c.2
  have hh := c.2
  exact ⟨n/2 - C.start c.1,by omega⟩

theorem centerIndex_rank {n : Nat} (C : BooleanChains n)
    (c : {d : C.Tag // 0 < C.size d}) :
    C.start c.1 + (centerIndex C c).val = n/2 := by
  have H := C.symmetric c.1 c.2
  have hh := c.2
  change C.start c.1 + (n/2 - C.start c.1) = n/2
  omega

def centerEquiv {n : Nat} (C : BooleanChains n) :
    {c : C.Tag // 0 < C.size c} ≃ Center n where
  toFun c := ⟨C.code ⟨c.1,centerIndex C c⟩,(C.rank c.1 (centerIndex C c)).trans (centerIndex_rank C c)⟩
  invFun w :=
    let z := C.code.symm w.1
    ⟨z.1,Nat.zero_lt_of_lt z.2.isLt⟩
  left_inv c := by
    apply Subtype.ext
    change (C.code.symm (C.code ⟨c.1,centerIndex C c⟩)).1 = c.1
    simp
  right_inv w := by
    let z := C.code.symm w.1
    have hp : 0 < C.size z.1 := Nat.zero_lt_of_lt z.2.isLt
    have hr : C.start z.1 + z.2.val = n/2 := by
      rw [← C.rank z.1 z.2]
      change (∑ j, bitRank (C.code (C.code.symm w.1) j)) = _
      rw [C.code.apply_symm_apply]
      exact w.2
    have hk : centerIndex C ⟨z.1,hp⟩ = z.2 := by
      apply Fin.ext
      change n/2 - C.start z.1 = z.2.val
      omega
    apply Subtype.ext
    change C.code ⟨z.1,centerIndex C ⟨z.1,hp⟩⟩ = w.1
    rw [hk]
    exact C.code.apply_symm_apply w.1

def trueSupport {n : Nat} (w : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => w j = true

theorem card_trueSupport {n : Nat} (w : Fin n → Bool) :
    (trueSupport w).card = ∑ j, bitRank (w j) := by
  rw [trueSupport,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases w j <;> simp [bitRank]

noncomputable def centerSubsets (n : Nat) : Center n ≃
    ↥(Finset.powersetCard (n/2) (Finset.univ : Finset (Fin n))) where
  toFun w := ⟨trueSupport w.1,by
    rw [Finset.mem_powersetCard_univ,card_trueSupport]
    exact w.2⟩
  invFun a := ⟨fun j => decide (j ∈ a.1),by
    rw [← card_trueSupport]
    have he : trueSupport (fun j => decide (j ∈ a.1)) = a.1 := by
      ext j
      simp [trueSupport]
    rw [he]
    exact Finset.mem_powersetCard_univ.mp a.2⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    cases h : w.1 j <;> simp [trueSupport,h]
  right_inv a := by
    apply Subtype.ext
    ext j
    simp [trueSupport]

theorem card_center (n : Nat) :
    Fintype.card (Center n) = n.choose (n/2) := by
  rw [Fintype.card_congr (centerSubsets n), Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

abbrev LastThree {n : Nat} (C : BooleanChains n) :=
  {w : Fin n → Bool //
    C.size (C.code.symm w).1 ≤ (C.code.symm w).2.val+3}

private theorem sigma_ext_val {T : Type} {d : T → Nat} {a b : Σ c : T,Fin (d c)}
    (h₁ : a.1 = b.1) (h₂ : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨c,j⟩
  rcases b with ⟨e,k⟩
  change c = e at h₁
  subst e
  have h : j = k := Fin.ext h₂
  subst k
  rfl

def lastThreeEmbedding {n : Nat} (C : BooleanChains n) :
    LastThree C ↪ (Center n × Fin 3) where
  toFun w :=
    let z := C.code.symm w.1
    (centerEquiv C ⟨z.1,Nat.zero_lt_of_lt z.2.isLt⟩,
      ⟨C.size z.1-1-z.2.val,by
        have hi := z.2.isLt
        have hw := w.2
        change C.size z.1 ≤ z.2.val+3 at hw
        omega⟩)
  inj' := by
    intro a b h
    let z := C.code.symm a.1
    let w := C.code.symm b.1
    have htag : z.1 = w.1 := by
      have hh : centerEquiv C ⟨z.1,Nat.zero_lt_of_lt z.2.isLt⟩ =
          centerEquiv C ⟨w.1,Nat.zero_lt_of_lt w.2.isLt⟩ := congrArg Prod.fst h
      exact congrArg Subtype.val ((centerEquiv C).injective hh)
    have hpos : z.2.val = w.2.val := by
      have hh : C.size z.1-1-z.2.val = C.size w.1-1-w.2.val :=
        congrArg (fun p : Center n × Fin 3 => p.2.val) h
      have hz := z.2.isLt
      have hw := w.2.isLt
      have hsize := congrArg C.size htag
      omega
    apply Subtype.ext
    exact C.code.symm.injective (sigma_ext_val htag hpos)

noncomputable instance {n : Nat} (C : BooleanChains n) : Fintype (LastThree C) :=
  Fintype.ofFinite _

theorem lastThree_card_le {n : Nat} (C : BooleanChains n) :
    Fintype.card (LastThree C) ≤ 3 * n.choose (n/2) := by
  calc
    _ ≤ Fintype.card (Center n × Fin 3) :=
      Fintype.card_le_of_injective _ (lastThreeEmbedding C).injective
    _ = _ := by rw [Fintype.card_prod,card_center,Fintype.card_fin,Nat.mul_comm]

end InvariantsUniversality.Transport.ProductMonge

namespace InvariantsUniversality.Transport.ProductMonge

abbrev PairedSlots (m : Nat) := (Fin (m/2) × Bool) ⊕ Fin (m%2)

def splitPairPositions (m : Nat) (k : Fin m) : PairedSlots m :=
  if h : k.val < 2*(m/2) then
    .inl (⟨k.val/2,by omega⟩,decide (k.val%2 = 1))
  else
    .inr ⟨k.val-2*(m/2),by have := k.isLt; omega⟩

def joinPairPositions (m : Nat) (k : PairedSlots m) : Fin m :=
  match k with
  | .inl (j,b) => ⟨2*j.val + bitRank b,by
      have hj := j.isLt
      cases b <;> simp [bitRank] <;> omega⟩
  | .inr j => ⟨2*(m/2)+j.val,by have := j.isLt; omega⟩

theorem joinPairPositions_split (m : Nat) (k : Fin m) :
    joinPairPositions m (splitPairPositions m k) = k := by
  have hk := k.isLt
  by_cases h : k.val < 2*(m/2)
  · rw [splitPairPositions,dite_eq_left h]
    apply Fin.ext
    change 2*(k.val/2) + bitRank (decide (k.val%2 = 1)) = k.val
    by_cases h' : k.val%2 = 1
    · simp [bitRank,h']
      omega
    · simp [bitRank,h']
      omega
  · rw [splitPairPositions,dite_eq_right h]
    apply Fin.ext
    change 2*(m/2)+(k.val-2*(m/2))=k.val
    omega

theorem splitPairPositions_join (m : Nat) (k : PairedSlots m) :
    splitPairPositions m (joinPairPositions m k) = k := by
  rcases k with ⟨j,b⟩|j
  · have hj := j.isLt
    cases b with
    | false =>
      have h : (joinPairPositions m (.inl (j,false))).val < 2*(m/2) := by
        change 2*j.val+0 < _
        omega
      unfold splitPairPositions
      rw [dite_eq_left h]
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        change (2*j.val+bitRank false)/2=j.val
        simp [bitRank]
      · change decide ((2*j.val+bitRank false)%2=1) = false
        simp [bitRank]
    | true =>
      have h : (joinPairPositions m (.inl (j,true))).val < 2*(m/2) := by
        change 2*j.val+1 < _
        omega
      unfold splitPairPositions
      rw [dite_eq_left h]
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        change (2*j.val+bitRank true)/2=j.val
        change (2*j.val+1)/2=j.val
        omega
      · change decide ((2*j.val+bitRank true)%2=1) = true
        simp [bitRank]
  · have hj := j.isLt
    have h : ¬(joinPairPositions m (.inr j)).val < 2*(m/2) := by
      change ¬2*(m/2)+j.val < 2*(m/2)
      omega
    unfold splitPairPositions
    rw [dite_eq_right h]
    apply congrArg Sum.inr
    apply Fin.ext
    change (2*(m/2)+j.val)-2*(m/2)=j.val
    omega

def pairedPositions (m : Nat) : Fin m ≃ PairedSlots m where
  toFun := splitPairPositions m
  invFun := joinPairPositions m
  left_inv := joinPairPositions_split m
  right_inv := splitPairPositions_join m

theorem pair_wrap_in_last_three (m : Nat) (j : Fin (m/2)) (b : Bool)
    (h : ¬j.val+1<m/2) :
    m ≤ (joinPairPositions m (.inl (j,b))).val+3 := by
  have hj := j.isLt
  change m ≤ 2*j.val + bitRank b + 3
  omega

theorem singleton_in_last_three (m : Nat) (j : Fin (m%2)) :
    m ≤ (joinPairPositions m (.inr j)).val+3 := by
  have hj := j.isLt
  change m ≤ 2*(m/2)+j.val+3
  omega

theorem next_pair_monotone (m : Nat) (j : Fin (m/2)) (a b : Bool)
    (h : j.val+1<m/2) :
    joinPairPositions m (.inl (j,a)) ≤
      joinPairPositions m (.inl (⟨j.val+1,h⟩,b)) := by
  change 2*j.val+bitRank a ≤ 2*(j.val+1)+bitRank b
  have ha : bitRank a ≤ 1 := by cases a <;> decide
  omega

def advancePairPositions (m : Nat) : Equiv.Perm (Fin m) :=
  (pairedPositions m).trans
    ((Equiv.sumCongr (Equiv.prodCongr (finRotate (m/2)) (Equiv.refl Bool))
      (Equiv.refl (Fin (m%2)))).trans (pairedPositions m).symm)

theorem advancePair_inl (m : Nat) (j : Fin (m/2)) (b : Bool) :
    advancePairPositions m (joinPairPositions m (.inl (j,b))) =
      joinPairPositions m (.inl (finRotate (m/2) j,b)) := by
  change joinPairPositions m ((Equiv.sumCongr (Equiv.prodCongr (finRotate (m/2))
    (Equiv.refl Bool)) (Equiv.refl (Fin (m%2)))) (splitPairPositions m
      (joinPairPositions m (.inl (j,b))))) = _
  rw [splitPairPositions_join]
  rfl

theorem advancePair_inr (m : Nat) (j : Fin (m%2)) :
    advancePairPositions m (joinPairPositions m (.inr j)) =
      joinPairPositions m (.inr j) := by
  change joinPairPositions m ((Equiv.sumCongr (Equiv.prodCongr (finRotate (m/2))
    (Equiv.refl Bool)) (Equiv.refl (Fin (m%2)))) (splitPairPositions m
      (joinPairPositions m (.inr j)))) = _
  rw [splitPairPositions_join]
  rfl

theorem advancePair_monotone_reorientation (m : Nat) (j : Fin (m/2)) (a b : Bool)
    (h : j.val+1<m/2) :
    joinPairPositions m (.inl (j,a)) ≤
      joinPairPositions m (.inl (finRotate (m/2) j,b)) := by
  let : NeZero (m/2) := j.neZero
  have he : finRotate (m/2) j = ⟨j.val+1,h⟩ := by
    apply Fin.ext
    rw [finRotate_apply]
    exact Fin.val_add_one_of_lt' h
  rw [he]
  exact next_pair_monotone m j a b h

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

def advanceWord {n : Nat} (C : BooleanChains n) : Equiv.Perm (Fin n → Bool) :=
  C.code.symm.trans ((Equiv.sigmaCongrRight fun c => advancePairPositions (C.size c)).trans C.code)

def advanceWordWithBit {n : Nat} (C : BooleanChains n) (w : Fin n → Bool)
    (b : Bool) : Fin n → Bool :=
  let z := C.code.symm w
  match splitPairPositions (C.size z.1) z.2 with
  | .inl (j,_) => C.code ⟨z.1,joinPairPositions (C.size z.1) (.inl (finRotate _ j,b))⟩
  | .inr _ => w

theorem word_dominates_outside_last_three {n : Nat} (C : BooleanChains n)
    (w : Fin n → Bool) (b : Bool)
    (h : ¬ C.size (C.code.symm w).1 ≤ (C.code.symm w).2.val+3) :
    ∀ j, bitRank (w j) ≤ bitRank (advanceWordWithBit C w b j) := by
  let z := C.code.symm w
  have hW : C.code z = w := C.code.apply_symm_apply w
  cases hs : splitPairPositions (C.size z.1) z.2 with
  | inl u =>
    rcases u with ⟨p,a⟩
    have hz : joinPairPositions (C.size z.1) (.inl (p,a)) = z.2 := by
      rw [← hs,joinPairPositions_split]
    have hnr : p.val+1 < C.size z.1/2 := by
      by_contra hh
      have hw := pair_wrap_in_last_three (C.size z.1) p a hh
      rw [hz] at hw
      exact h hw
    intro j
    change bitRank (w j) ≤ bitRank ((match splitPairPositions (C.size z.1) z.2 with
      | .inl (p,_) => C.code ⟨z.1,joinPairPositions (C.size z.1) (.inl (finRotate _ p,b))⟩
      | .inr _ => w) j)
    rw [hs]
    change bitRank (w j) ≤
      bitRank (C.code ⟨z.1,joinPairPositions (C.size z.1) (.inl (finRotate _ p,b))⟩ j)
    have hz' : (⟨z.1,joinPairPositions (C.size z.1) (.inl (p,a))⟩ :
        Σ c : C.Tag, Fin (C.size c)) = z := by rw [hz]
    have hword := hW.symm.trans (congrArg C.code hz'.symm)
    rw [hword]
    exact C.mono z.1
      (advancePair_monotone_reorientation (C.size z.1) p a b hnr) j
  | inr p =>
    have hz : joinPairPositions (C.size z.1) (.inr p) = z.2 := by
      rw [← hs,joinPairPositions_split]
    have hw := singleton_in_last_three (C.size z.1) p
    rw [hz] at hw
    exact (h hw).elim

section FairLaw

variable {n : Nat} [MeasurableSpace (Fin n → Bool)] [MeasurableSingletonClass (Fin n → Bool)]

theorem advanceWord_preserves_uniform (C : BooleanChains n) :
    (uniformOn (univ : Set (Fin n → Bool))).map (advanceWord C) =
      uniformOn (univ : Set (Fin n → Bool)) := by
  apply Measure.ext
  intro s hs
  have hm : Measurable (advanceWord C) := measurable_of_finite _
  rw [Measure.map_apply hm hs,uniformOn_univ,uniformOn_univ,
    Measure.count_apply (hm hs),Measure.count_apply hs]
  rw [Set.encard_preimage_of_bijective (advanceWord C).bijective]

theorem lastThree_fair_probability_le (C : BooleanChains n) :
    uniformOn (univ : Set (Fin n → Bool))
      {w | C.size (C.code.symm w).1 ≤ (C.code.symm w).2.val+3} ≤
      ((3 * n.choose (n/2) : Nat) : ℝ≥0∞) / ((2^n : Nat) : ℝ≥0∞) := by
  let A : Set (Fin n → Bool) := {w | C.size (C.code.symm w).1 ≤ (C.code.symm w).2.val+3}
  have hA : A.Finite := A.toFinite
  have hMeasure : MeasurableSet A := hA.measurableSet
  change uniformOn (univ : Set (Fin n → Bool)) A ≤ _
  rw [uniformOn_univ,Measure.count_apply hMeasure]
  change ((ENat.card (LastThree C) : ℝ≥0∞) / Fintype.card (Fin n → Bool)) ≤ _
  rw [@ENat.card_eq_coe_fintype_card (LastThree C) (instFintypeLastThree C),
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  push_cast
  exact ENNReal.div_le_div (by exact_mod_cast lastThree_card_le C) le_rfl

end FairLaw

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

abbrev ChainKey {n : Nat} (C : BooleanChains n) :=
  (Σ c : C.Tag, Fin (C.size c / 2)) ⊕ (Σ c : C.Tag, Fin (C.size c % 2))

def wordRead {n : Nat} (C : BooleanChains n) :
    (Fin n → Bool) ≃ (Σ c : C.Tag, PairedSlots (C.size c)) :=
  C.code.symm.trans (Equiv.sigmaCongrRight fun c => pairedPositions (C.size c))

def keyOf {n : Nat} (C : BooleanChains n) (z : Σ c : C.Tag, PairedSlots (C.size c)) :
    ChainKey C :=
  match z with
  | ⟨c,.inl (j,_)⟩ => .inl ⟨c,j⟩
  | ⟨c,.inr j⟩ => .inr ⟨c,j⟩

def readKey {n : Nat} (C : BooleanChains n) (w : Fin n → Bool) : ChainKey C :=
  keyOf C (wordRead C w)

def pairedWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) (b : Bool) : Fin n → Bool :=
  (wordRead C).symm ⟨c,.inl (j,b)⟩

theorem pairedWord_ne {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) :
    pairedWord C c j false ≠ pairedWord C c j true := by
  intro h
  have e := (wordRead C).symm.injective h
  cases e

theorem readKey_pairedWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) (b : Bool) :
    readKey C (pairedWord C c j b) = .inl ⟨c,j⟩ := by
  unfold readKey pairedWord
  rw [(wordRead C).apply_symm_apply]
  rfl

theorem pairFiber {n : Nat} (C : BooleanChains n) (c : C.Tag) (j : Fin (C.size c / 2)) :
    readKey C ⁻¹' {Sum.inl ⟨c,j⟩} = {pairedWord C c j false, pairedWord C c j true} := by
  ext w
  constructor
  · intro hw
    change readKey C w = .inl ⟨c,j⟩ at hw
    cases e : wordRead C w with
    | mk c' s =>
      cases s with
      | inl p =>
        rcases p with ⟨j',b⟩
        have he : (⟨c',j'⟩ : Σ a : C.Tag, Fin (C.size a / 2)) = ⟨c,j⟩ := by
          unfold readKey at hw
          rw [e] at hw
          exact Sum.inl.inj hw
        have he' : (⟨c',Sum.inl (j',b)⟩ : Σ a : C.Tag, PairedSlots (C.size a)) =
            ⟨c,Sum.inl (j,b)⟩ :=
          congrArg (fun z : (Σ a : C.Tag, Fin (C.size a / 2)) => (⟨z.1,Sum.inl (z.2,b)⟩ : Σ a : C.Tag, PairedSlots (C.size a))) he
        have eqw : w = pairedWord C c j b := by
          apply (wordRead C).injective
          rw [pairedWord,(wordRead C).apply_symm_apply,e,he']
        cases b <;> rw [eqw] <;> simp
      | inr p =>
        unfold readKey at hw
        rw [e] at hw
        cases hw
  · intro hw
    simp only [mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with eqw|eqw <;>
      rw [eqw,mem_preimage,mem_singleton_iff,readKey_pairedWord]

def singleWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c % 2)) : Fin n → Bool :=
  (wordRead C).symm ⟨c,.inr j⟩

def orientationOf {n : Nat} (C : BooleanChains n)
    (z : Σ c : C.Tag, PairedSlots (C.size c)) (spare : Bool) : Bool :=
  match z with
  | ⟨_,.inl (_,b)⟩ => b
  | ⟨_,.inr _⟩ => spare

def wordOrientation {n : Nat} (C : BooleanChains n) (w : Fin n → Bool) (spare : Bool) : Bool :=
  orientationOf C (wordRead C w) spare

def isPairedKey {n : Nat} {C : BooleanChains n} (k : ChainKey C) : Prop :=
  match k with
  | .inl _ => True
  | .inr _ => False

theorem orientation_padding_irrelevant {n : Nat} (C : BooleanChains n)
    (w : Fin n → Bool) (a b : Bool) (h : isPairedKey (readKey C w)) :
    wordOrientation C w a = wordOrientation C w b := by
  unfold wordOrientation
  unfold readKey at h
  cases e : wordRead C w with
  | mk c s =>
    cases s with
    | inl p => rcases p with ⟨j,t⟩; rfl
    | inr j => exact (show False from by rw [e] at h; exact h).elim

def wordSample {n : Nat} (C : BooleanChains n) (k : ChainKey C) (b : Bool) :
    Fin n → Bool :=
  match k with
  | .inl ⟨c,j⟩ => pairedWord C c j b
  | .inr ⟨c,j⟩ => singleWord C c j

def readKeyBit {n : Nat} (C : BooleanChains n) (x : (Fin n → Bool) × Bool) :
    ChainKey C × Bool :=
  (readKey C x.1, wordOrientation C x.1 x.2)

theorem readKey_singleWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c % 2)) :
    readKey C (singleWord C c j) = .inr ⟨c,j⟩ := by
  unfold readKey singleWord
  rw [(wordRead C).apply_symm_apply]
  rfl

theorem orientation_pairedWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) (b spare : Bool) :
    wordOrientation C (pairedWord C c j b) spare = b := by
  unfold wordOrientation pairedWord
  rw [(wordRead C).apply_symm_apply]
  rfl

theorem orientation_singleWord {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c % 2)) (spare : Bool) :
    wordOrientation C (singleWord C c j) spare = spare := by
  unfold wordOrientation singleWord
  rw [(wordRead C).apply_symm_apply]
  rfl

theorem sample_readKeyBit {n : Nat} (C : BooleanChains n) (w : Fin n → Bool)
    (spare : Bool) :
    wordSample C (readKey C w) (wordOrientation C w spare) = w := by
  apply (wordRead C).injective
  unfold readKey wordOrientation
  cases e : wordRead C w with
  | mk c s =>
    cases s with
    | inl p =>
      rcases p with ⟨j,b⟩
      simp [keyOf,orientationOf,wordSample,pairedWord]
    | inr j =>
      simp [keyOf,wordSample,singleWord]

theorem singleFiber {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c % 2)) :
    readKey C ⁻¹' {Sum.inr ⟨c,j⟩} = {singleWord C c j} := by
  ext w
  constructor
  · intro h
    change readKey C w = .inr ⟨c,j⟩ at h
    change w = singleWord C c j
    rw [← sample_readKeyBit C w false,h]
    rfl
  · intro h
    change w = singleWord C c j at h
    rw [h,mem_preimage,mem_singleton_iff,readKey_singleWord]

theorem pairedKeyBitFiber {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) (b : Bool) :
    readKeyBit C ⁻¹' {(.inl ⟨c,j⟩, b)} =
      {pairedWord C c j b} ×ˢ (univ : Set Bool) := by
  ext x
  rcases x with ⟨w,a⟩
  change readKeyBit C (w,a) = (.inl ⟨c,j⟩,b) ↔
    w = pairedWord C c j b ∧ a ∈ (univ : Set Bool)
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change readKey C w = .inl ⟨c,j⟩ at h₁
    change wordOrientation C w a = b at h₂
    exact ⟨by rw [← sample_readKeyBit C w a,h₁,h₂]; rfl,mem_univ a⟩
  · rintro ⟨rfl,_⟩
    exact Prod.ext (readKey_pairedWord C c j b) (orientation_pairedWord C c j b a)

theorem singleKeyBitFiber {n : Nat} (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c % 2)) (b : Bool) :
    readKeyBit C ⁻¹' {(.inr ⟨c,j⟩,b)} = {singleWord C c j} ×ˢ {b} := by
  ext x
  rcases x with ⟨w,a⟩
  change readKeyBit C (w,a) = (.inr ⟨c,j⟩,b) ↔ w = singleWord C c j ∧ a = b
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change readKey C w = .inr ⟨c,j⟩ at h₁
    change wordOrientation C w a = b at h₂
    have hw : w = singleWord C c j := by rw [← sample_readKeyBit C w a,h₁]; rfl
    rw [hw,orientation_singleWord] at h₂
    exact ⟨hw,h₂⟩
  · rintro ⟨rfl,rfl⟩
    exact Prod.ext (readKey_singleWord C c j) (orientation_singleWord C c j a)

variable {n : Nat} [MeasurableSpace (Fin n → Bool)] [MeasurableSingletonClass (Fin n → Bool)]

theorem fair_bit_of_paired_key (C : BooleanChains n) (c : C.Tag)
    (j : Fin (C.size c / 2)) (b : Bool) :
    uniformOn (readKey C ⁻¹' {Sum.inl ⟨c,j⟩}) {pairedWord C c j b} = (1 : ℝ≥0∞)/2 := by
  rw [pairFiber]
  let a := pairedWord C c j false
  let d := pairedWord C c j true
  let w := pairedWord C c j b
  let S : Finset (Fin n → Bool) := {a,d}
  let T : Finset (Fin n → Bool) := {w}
  have hs : (S : Set (Fin n → Bool)) = {pairedWord C c j false,pairedWord C c j true} := by
    simp [S,a,d]
  have ht : (T : Set (Fin n → Bool)) = {pairedWord C c j b} := by simp [T,w]
  rw [← hs,← ht,uniformOn_apply_finset]
  have hsub : T ⊆ S := by
    intro y hy
    have hy' : y = w := by simpa [T] using hy
    subst y
    cases b <;> simp [w,S,a,d]
  rw [Finset.inter_eq_right.mpr hsub]
  have hS : S.card = 2 := by simp [S,a,d,pairedWord_ne C c j]
  rw [hS]
  simp [T]

theorem readKey_surjective {n : Nat} (C : BooleanChains n) :
    Function.Surjective (readKey C) := by
  intro k
  rcases k with ⟨c,j⟩|⟨c,j⟩
  · exact ⟨pairedWord C c j false,readKey_pairedWord C c j false⟩
  · exact ⟨singleWord C c j,readKey_singleWord C c j⟩

theorem uniformOn_singleton_mass {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] (a : A) :
    uniformOn (univ : Set A) {a} = (1 : ℝ≥0∞) / (Fintype.card A) := by
  rw [uniformOn_univ]
  have h := Measure.count_apply_finset ({a} : Finset A)
  simpa only [Finset.coe_singleton,Finset.card_singleton,Nat.cast_one] using
    congrArg (· / (Fintype.card A : ℝ≥0∞)) h

theorem uniformOn_pair_mass {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] (a b : A) (h : a ≠ b) :
    uniformOn (univ : Set A) {a,b} = (2 : ℝ≥0∞) / (Fintype.card A) := by
  rw [uniformOn_univ]
  have hmem : a ∉ ({b} : Finset A) := by simpa using h
  have hcard : ({a,b} : Finset A).card = 2 := by
    rw [Finset.card_insert_of_notMem hmem,Finset.card_singleton]
  have e := Measure.count_apply_finset ({a,b} : Finset A)
  simpa only [Finset.coe_insert,Finset.coe_singleton,hcard,Nat.cast_ofNat] using
    congrArg (· / (Fintype.card A : ℝ≥0∞)) e

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

theorem uniform_word_eq_pi (d : Nat) :
    @uniformOn (Fin d → Bool) MeasurableSpace.pi (univ : Set (Fin d → Bool)) =
      Measure.pi (fun _ : Fin d => uniformOn (univ : Set Bool)) := by
  have e : (Set.univ : Set (Fin d)).pi (fun _ => (Set.univ : Set Bool)) =
      (Set.univ : Set (Fin d → Bool)) := by ext x; simp
  have h := uniformOn_pi (ι := Fin d) (f := fun _ => (Set.univ : Set Bool))
  rwa [e] at h

theorem readKeyBit_map_uniform_exact (C : BooleanChains n) [MeasurableSpace (ChainKey C)]
    [MeasurableSingletonClass (ChainKey C)] :
    ((uniformOn (univ : Set (Fin n → Bool))).prod (uniformOn (univ : Set Bool))).map
      (readKeyBit C) =
      ((uniformOn (univ : Set (Fin n → Bool))).map (readKey C)).prod
        (uniformOn (univ : Set Bool)) := by
  have : Countable (ChainKey C) := (readKey_surjective C).countable
  apply Measure.ext_of_singleton
  rintro ⟨key,b⟩
  rw [Measure.map_apply (measurable_of_countable (readKeyBit C)) (measurableSet_singleton _)]
  conv_rhs =>
    rw [← singleton_prod_singleton,Measure.prod_prod,
      Measure.map_apply (measurable_of_countable (readKey C)) (measurableSet_singleton _)]
  have hfair : uniformOn (univ : Set Bool) {b} = (1 : ℝ≥0∞)/2 := by
    simpa using uniformOn_singleton_mass b
  rcases key with ⟨c,j⟩|⟨c,j⟩
  · rw [pairedKeyBitFiber,Measure.prod_prod,pairFiber,
      uniformOn_pair_mass _ _ (pairedWord_ne C c j),uniformOn_singleton_mass,
      measure_univ,mul_one,hfair]
    generalize (Fintype.card (Fin n → Bool) : ℝ≥0∞) = N
    calc
      1 / N = (2 * (1/2)) / N := by
        rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
      _ = 2 / N * (1/2) := by simp only [div_eq_mul_inv,one_mul]; ac_rfl
  · rw [singleKeyBitFiber,Measure.prod_prod,singleFiber]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def fairDigit : Measure Bool := uniformOn (univ : Set Bool)

instance instProbFairDigit : IsProbabilityMeasure fairDigit := by
  unfold fairDigit
  infer_instance

noncomputable def fairWords (n : Nat) : Measure (Fin n → Bool) := uniformOn univ

instance instProbFairWords (n : Nat) : IsProbabilityMeasure (fairWords n) := by
  unfold fairWords
  infer_instance

def allKeyOrientations (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    (x : (∀ i, Fin (d i) → Bool) × (Nat → Bool)) :
      (∀ i, ChainKey (C i)) × (Nat → Bool) :=
  (fun i => readKey (C i) (x.1 i),fun i => wordOrientation (C i) (x.1 i) (x.2 i))

theorem full_key_orientation_law (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    ((Measure.infinitePi (fun i => fairWords (d i))).prod
      (Measure.infinitePi (fun _ : Nat => fairDigit))).map (allKeyOrientations d C) =
    (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
      (Measure.infinitePi (fun _ : Nat => fairDigit)) := by
  let μ := fun i => fairWords (d i)
  let ν := fun _ : Nat => fairDigit
  let γ := fun i => (μ i).map (readKey (C i))
  let enc (w : ∀ i, (Fin (d i) → Bool) × Bool) (i : Nat) := readKeyBit (C i) (w i)
  have he (i : Nat) : Measurable (readKeyBit (C i)) := measurable_of_countable _
  have henc : Measurable enc := Measurable.of_eval fun i => (he i).comp (measurable_pi_apply i)
  have hγ (i : Nat) : IsProbabilityMeasure (γ i) := ⟨by
    change ((μ i).map (readKey (C i))) univ = 1
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,Set.preimage_univ,
      measure_univ]⟩
  change ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (allKeyOrientations d C) =
    (Measure.infinitePi γ).prod (Measure.infinitePi ν)
  have hfun : (unzip ∘ enc) ∘ zip = allKeyOrientations d C := rfl
  rw [← hfun,← Measure.map_map (measurable_unzip.comp henc) measurable_zip,
    infinitePi_map_zip,← Measure.map_map measurable_unzip henc,
    Measure.infinitePi_map_pi _ he]
  have hrows : (fun i => ((μ i).prod (ν i)).map (readKeyBit (C i))) =
      (fun i => (γ i).prod (ν i)) := by
    funext i
    exact readKeyBit_map_uniform_exact (C i)
  rw [hrows,infinitePi_map_unzip]

theorem physical_paired_orientation_law {I : Type*} (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    [MeasurableSpace Nat] [MeasurableSingletonClass Nat]
    (r : (∀ i, ChainKey (C i)) → I → Nat)
    (hr : ∀ i, Measurable (fun a => r a i))
    (hInj : ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      Function.Injective (r a))
    (hPaired : ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      ∀ i, isPairedKey (a (r a i))) :
    (Measure.infinitePi (fun i => fairWords (d i))).map
      (fun w =>
        let a := fun j => readKey (C j) (w j)
        (a,fun i => wordOrientation (C (r a i)) (w (r a i)) false)) =
      (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : I => fairDigit)) := by
  let μ := Measure.infinitePi (fun i => fairWords (d i))
  let κ := Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  let K := ∀ i, ChainKey (C i)
  let W := ∀ i, Fin (d i) → Bool
  let p : W × (Nat → Bool) → K × (Nat → Bool) := allKeyOrientations d C
  let pick : K × (Nat → Bool) → K × (I → Bool) :=
    fun x => (x.1,fun i => x.2 (r x.1 i))
  let phys : W → K × (I → Bool) :=
    fun w =>
      let a := fun j => readKey (C j) (w j)
      (a,fun i => wordOrientation (C (r a i)) (w (r a i)) false)
  have hk (j : Nat) : Measurable (readKey (C j)) := measurable_of_countable _
  have ho (j : Nat) : Measurable (readKeyBit (C j)) := measurable_of_countable _
  have hp : Measurable p := by
    change Measurable (allKeyOrientations d C)
    unfold allKeyOrientations
    refine (Measurable.of_eval fun i => (hk i).comp ((measurable_pi_apply i).comp
      measurable_fst)).prodMk (Measurable.of_eval ?_)
    intro i
    have hread : Measurable (fun u : W × (Nat → Bool) => (u.1 i,u.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_snd.comp (ho i)).comp hread
  have hPick : Measurable pick := measurable_fst.prodMk (measurable_reindex_product r hr)
  have hPhys : Measurable phys := by
    have hf : phys = pick ∘ p ∘ (fun w : W => (w,fun _ : Nat => false)) := rfl
    rw [hf]
    exact hPick.comp (hp.comp (measurable_id.prodMk measurable_const))
  have hFull : (μ.prod β).map p = κ.prod β := full_key_orientation_law d C
  have hFullyPaired : ∀ᵐ u ∂(μ.prod β), ∀ i, isPairedKey ((p u).1 (r (p u).1 i)) := by
    refine ae_of_ae_map (μ := μ.prod β) (p := fun a : K => ∀ i, isPairedKey (a (r a i)))
      ((measurable_fst.comp hp).aemeasurable) ?_
    rw [← Measure.map_map measurable_fst hp,hFull,measurePreserving_fst.map_eq]
    exact hPaired
  have hExact : phys ∘ Prod.fst =ᵐ[μ.prod β] pick ∘ p := by
    filter_upwards [hFullyPaired] with u hu
    change ∀ i, isPairedKey ((p u).1 (r (p u).1 i)) at hu
    change phys u.1 = pick (p u)
    apply Prod.ext (show (phys u.1).1 = (pick (p u)).1 from rfl)
    funext i
    exact orientation_padding_irrelevant _ _ _ _ (hu i)
  change μ.map phys = κ.prod (Measure.infinitePi (fun _ : I => fairDigit))
  calc
    μ.map phys = ((μ.prod β).map Prod.fst).map phys := by rw [measurePreserving_fst.map_eq]
    _ = (μ.prod β).map (phys ∘ Prod.fst) := Measure.map_map hPhys measurable_fst
    _ = (μ.prod β).map (pick ∘ p) := Measure.map_congr hExact
    _ = ((μ.prod β).map p).map pick := (Measure.map_map hPick hp).symm
    _ = κ.prod (Measure.infinitePi (fun _ : I => fairDigit)) := by
      rw [hFull]
      exact select_iid_given_parameter κ fairDigit r hr hInj

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical
open Function MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

def nextValid {A : Type*} (p : A → Nat → Prop) (a : A) (n k : Nat) : Prop :=
  (n ≤ k ∧ p a k) ∨ (k = n ∧ ∀ j, n ≤ j → ¬ p a j)

theorem exists_nextValid {A : Type*} (p : A → Nat → Prop) (a : A) (n : Nat) :
    ∃ k, nextValid p a n k := by
  by_cases h : ∃ k, n ≤ k ∧ p a k
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,Or.inl hk⟩
  · exact ⟨n,Or.inr ⟨rfl,fun j hj hp => h ⟨j,hj,hp⟩⟩⟩

noncomputable def firstAtLeast {A : Type*} (p : A → Nat → Prop) (a : A) (n : Nat) : Nat :=
  Nat.find (exists_nextValid p a n)

theorem firstAtLeast_ge {A : Type*} (p : A → Nat → Prop) (a : A) (n : Nat) :
    n ≤ firstAtLeast p a n := by
  rcases Nat.find_spec (exists_nextValid p a n) with e|e
  · exact e.1
  · exact e.1.ge

theorem firstAtLeast_le_candidate {A : Type*} (p : A → Nat → Prop) (a : A) {n j : Nat}
    (h : n ≤ j) (hp : p a j) : firstAtLeast p a n ≤ j :=
  Nat.find_min' (exists_nextValid p a n) (Or.inl ⟨h,hp⟩)

theorem firstAtLeast_hits {A : Type*} (p : A → Nat → Prop) (a : A) (n : Nat)
    (h : ∃ j, n ≤ j ∧ p a j) : p a (firstAtLeast p a n) := by
  rcases Nat.find_spec (exists_nextValid p a n) with e|e
  · exact e.2
  · obtain ⟨j,hj,hp⟩ := h
    exact (e.2 j hj hp).elim

theorem measurable_firstAtLeast {A : Type*} [MeasurableSpace A] (p : A → Nat → Prop)
    (hp : ∀ j, MeasurableSet {a | p a j}) (n : Nat) :
    Measurable (fun a => firstAtLeast p a n) := by
  apply measurable_find (fun a => exists_nextValid p a n)
  intro k
  change MeasurableSet {a | (n ≤ k ∧ p a k) ∨ (k = n ∧ ∀ j, n ≤ j → ¬ p a j)}
  have hfirst : MeasurableSet {a : A | n ≤ k ∧ p a k} := by
    by_cases h : n ≤ k
    · simpa only [h,true_and] using hp k
    · simp [h]
  have hrest : MeasurableSet {a : A | ∀ j, n ≤ j → ¬ p a j} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : n ≤ j
    · simpa only [h,true_implies,← Set.compl_ofPred] using (hp j).compl
    · simp [h]
  have hlast : MeasurableSet {a : A | k = n ∧ ∀ j, n ≤ j → ¬p a j} := by
    by_cases h : k = n
    · simpa only [h,true_and] using hrest
    · simp [h]
  exact hfirst.union hlast

noncomputable def orderedRead {A : Type*} (p : A → Nat → Prop) (a : A) : Nat → Nat
  | 0 => firstAtLeast p a 0
  | k+1 => firstAtLeast p a (orderedRead p a k+1)

theorem orderedRead_strictMono {A : Type*} (p : A → Nat → Prop) (a : A) :
    StrictMono (orderedRead p a) :=
  strictMono_nat_of_lt_succ fun k => firstAtLeast_ge p a (orderedRead p a k+1)

theorem orderedRead_ge_rank {A : Type*} (p : A → Nat → Prop) (a : A) (k : Nat) :
    k ≤ orderedRead p a k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_succ ih |>.trans (firstAtLeast_ge p a _)

theorem measurable_orderedRead {A : Type*} [MeasurableSpace A] (p : A → Nat → Prop)
    (hp : ∀ j, MeasurableSet {a | p a j}) (k : Nat) : Measurable (fun a => orderedRead p a k) := by
  induction k with
  | zero => exact measurable_firstAtLeast p hp 0
  | succ k ih =>
    have hm : Measurable fun x : A × Nat => firstAtLeast p x.1 (x.2+1) :=
      measurable_from_prod_countable_left fun j => measurable_firstAtLeast p hp (j+1)
    exact hm.comp (measurable_id.prodMk ih)

theorem orderedRead_hits {A : Type*} (p : A → Nat → Prop) (a : A)
    (h : ∀ n, ∃ j, n ≤ j ∧ p a j) (k : Nat) :
    p a (orderedRead p a k) := by
  cases k with
  | zero => exact firstAtLeast_hits p a _ (h _)
  | succ k => exact firstAtLeast_hits p a _ (h _)

theorem orderedRead_covers {A : Type*} (p : A → Nat → Prop) (a : A) (j : Nat)
    (hp : p a j) : ∃ k, orderedRead p a k = j := by
  have hex : ∃ k, j ≤ orderedRead p a k := ⟨j,orderedRead_ge_rank p a j⟩
  have hs := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero =>
    rw [e] at hs
    exact ⟨0,le_antisymm (firstAtLeast_le_candidate p a (Nat.zero_le j) hp) hs⟩
  | succ k =>
    have hm : k < Nat.find hex := by rw [e]; exact Nat.lt_succ_self _
    have hl : orderedRead p a k < j := Nat.lt_of_not_ge (Nat.find_min hex hm)
    rw [e] at hs
    have hh : orderedRead p a (k+1) ≤ j :=
      firstAtLeast_le_candidate p a hl hp
    exact ⟨k+1,le_antisymm hh hs⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped ENNReal

namespace InvariantsUniversality.Transport.ProductMonge

theorem centralBinom_sq_bound (m : Nat) : (m+1) * (m.centralBinom)^2 ≤ (4^m)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hc : 4*(2*m+1)^2*(m+2) ≤ 16*(m+1)^3 := by
      calc
        4*(2*m+1)^2*(m+2) ≤ 4*(2*m+1)^2*(m+2)+(12*m+8) := Nat.le_add_right _ _
        _ = 16*(m+1)^3 := by ring
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    change (m+1)^2 * ((m+2) * ((m+1).centralBinom)^2) ≤
      (m+1)^2 * (4^(m+1))^2
    calc
      _ = (m+2) * ((m+1)*(m+1).centralBinom)^2 := by ring
      _ = (4*(2*m+1)^2*(m+2)) * (m.centralBinom)^2 := by rw [hr]; ring
      _ ≤ (16*(m+1)^3) * (m.centralBinom)^2 := Nat.mul_le_mul_right _ hc
      _ = (16*(m+1)^2) * ((m+1)*(m.centralBinom)^2) := by ring
      _ ≤ (16*(m+1)^2) * (4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = (m+1)^2 * (4^(m+1))^2 := by rw [pow_succ (4 : Nat) m]; ring

def sparseHalfLength (i : Nat) : Nat := 4^(i+2)

def sparseFairLength (i : Nat) : Nat := 2*sparseHalfLength i

theorem sparseCentral_mass_nat (i : Nat) :
    2^(i+2) * (sparseHalfLength i).centralBinom ≤ 4^(sparseHalfLength i) := by
  have hM : (2^(i+2) : Nat)^2 = sparseHalfLength i := by
    unfold sparseHalfLength
    rw [← pow_mul, Nat.mul_comm (i+2),pow_mul]
    rfl
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2 : Nat) ≠ 0)).mp
  rw [mul_pow,hM]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (centralBinom_sq_bound _)

theorem sparseFair_bound (i : Nat) :
    ((3 * (sparseFairLength i).choose (sparseFairLength i/2) : Nat) : ℝ≥0∞) /
      ((2^(sparseFairLength i) : Nat) : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞)^i := by
  unfold sparseFairLength
  rw [Nat.mul_div_cancel_left (sparseHalfLength i) (by decide : 0 < 2),
    ← Nat.centralBinom_eq_two_mul_choose,pow_mul]
  change ((3 * (sparseHalfLength i).centralBinom : Nat) : ℝ≥0∞) /
      ((4^(sparseHalfLength i) : Nat) : ℝ≥0∞) ≤ (2⁻¹ : ℝ≥0∞)^i
  have h1 : 2^i * (3 * (sparseHalfLength i).centralBinom) ≤ 4^(sparseHalfLength i) := by
    calc
      _ ≤ 2^i * (4 * (sparseHalfLength i).centralBinom) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ = 2^(i+2) * (sparseHalfLength i).centralBinom := by rw [pow_add]; ring
      _ ≤ _ := sparseCentral_mass_nat i
  have hD : ((4^(sparseHalfLength i) : Nat) : ℝ≥0∞) ≠ 0 := by positivity
  have hT : ((4^(sparseHalfLength i) : Nat) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hP : (2 : ℝ≥0∞)^i ≠ 0 := by positivity
  have hQ : (2 : ℝ≥0∞)^i ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.inv_pow,← one_div]
  apply (ENNReal.le_div_iff_mul_le (.inl hP) (.inl hQ)).2
  have e : ((3*(sparseHalfLength i).centralBinom : Nat) : ℝ≥0∞) /
      ((4^(sparseHalfLength i) : Nat) : ℝ≥0∞) * (2 : ℝ≥0∞)^i =
      ((2 : ℝ≥0∞)^i * ((3*(sparseHalfLength i).centralBinom : Nat) : ℝ≥0∞)) /
        ((4^(sparseHalfLength i) : Nat) : ℝ≥0∞) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [e]
  apply (ENNReal.div_le_iff_le_mul (.inl hD) (.inl hT)).2
  rw [one_mul]
  exact_mod_cast h1

theorem sparseFair_summable :
    (∑' i, ((3 * (sparseFairLength i).choose (sparseFairLength i/2) : Nat) : ℝ≥0∞) /
      ((2^(sparseFairLength i) : Nat) : ℝ≥0∞)) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum sparseFair_bound)
  rw [ENNReal.tsum_geometric_two]
  exact ENNReal.ofNat_ne_top

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

abbrev FairDonorSlot := Nat ⊕ ((Nat × Nat) ⊕ Nat)

noncomputable def physicalDonorAddress {d : Nat → Nat}
    (C : (i : Nat) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (s : FairDonorSlot) : Nat :=
  orderedRead (fun a j => isPairedKey (a j)) a (fairReadAddress s)

theorem measurable_physicalDonorAddress {d : Nat → Nat}
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (s : FairDonorSlot) : Measurable (fun a => physicalDonorAddress C a s) := by
  apply measurable_orderedRead
  intro j
  have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
  exact ({k : ChainKey (C j) | isPairedKey k}.to_countable.measurableSet).preimage
    (measurable_pi_apply j)

theorem physicalDonorAddress_injective {d : Nat → Nat}
    (C : (i : Nat) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i)) :
    Function.Injective (physicalDonorAddress C a) :=
  ((orderedRead_strictMono _ a).injective).comp fairReadAddress_injective

theorem physicalDonorAddress_later {d : Nat → Nat}
    (C : (i : Nat) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (j k : Nat) : j < physicalDonorAddress C a (.inr (.inl (j,k))) := by
  have h := orderedRead_ge_rank (fun a j => isPairedKey (a j)) a
    (fairReadAddress (.inr (.inl (j,k))))
  have h' := donor_strictly_later j k
  change 2 * donorAddress (.inl (j,k)) + 1 ≤ physicalDonorAddress C a (.inr (.inl (j,k))) at h
  omega

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def readActualDonors (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) : (∀ i, ChainKey (C i)) × (FairDonorSlot → Bool) :=
  let a := fun j => readKey (C j) (w j)
  (a, fun s =>
    let j := physicalDonorAddress C a s
    wordOrientation (C j) (w j) false)

theorem measurable_readActualDonors (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (readActualDonors d C) := by
  have hk : Measurable fun w : ∀ i, Fin (d i) → Bool => fun j => readKey (C j) (w j) :=
    Measurable.of_eval fun j => (measurable_of_countable (readKey (C j))).comp (measurable_pi_apply j)
  have ho : Measurable (fun w : ∀ i, Fin (d i) → Bool =>
      fun j => wordOrientation (C j) (w j) false) :=
    Measurable.of_eval fun j => (measurable_of_countable (fun w : Fin (d j) → Bool =>
      wordOrientation (C j) w false)).comp (measurable_pi_apply j)
  have hread := measurable_reindex_product (B := Bool) (physicalDonorAddress C)
    (measurable_physicalDonorAddress C)
  exact (measurable_fst.prodMk hread).comp (hk.prodMk ho)

theorem read_actual_fair_donors (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (h : ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      ∀ n, ∃ j, n ≤ j ∧ isPairedKey (a j)) :
    (Measure.infinitePi (fun i => fairWords (d i))).map (readActualDonors d C) =
      (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : FairDonorSlot => fairDigit)) := by
  apply physical_paired_orientation_law d C (physicalDonorAddress C)
  · exact measurable_physicalDonorAddress C
  · exact ae_of_all _ (physicalDonorAddress_injective C)
  · filter_upwards [h] with a ha
    intro s
    exact orderedRead_hits (fun a j => isPairedKey (a j)) a ha _

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in

theorem singleton_key_in_exception {n : Nat} (C : BooleanChains n) (w : Fin n → Bool)
    (h : ¬ isPairedKey (readKey C w)) :
    C.size (C.code.symm w).1 ≤ (C.code.symm w).2.val + 3 := by
  unfold readKey at h
  cases e : wordRead C w with
  | mk c s =>
    cases s with
    | inl p =>
      obtain ⟨j,b⟩ := p
      rw [e] at h
      exact (h trivial).elim
    | inr j =>
      have ew : w = singleWord C c j := by
        apply (wordRead C).injective
        rw [singleWord,(wordRead C).apply_symm_apply,e]
      rw [ew]
      change C.size (C.code.symm (C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩)).1 ≤
        (C.code.symm (C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩)).2.val + 3
      rw [C.code.symm_apply_apply]
      exact singleton_in_last_three (C.size c) j

theorem almost_all_paired_keys (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞) :
    ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      ∀ n, ∃ j, n ≤ j ∧ isPairedKey (a j) := by
  let γ := fun i => (fairWords (d i)).map (readKey (C i))
  let κ := Measure.infinitePi γ
  let B := fun (i : Nat) => {a : ∀ j, ChainKey (C j) | ¬isPairedKey (a i)}
  have hγ (i : Nat) : IsProbabilityMeasure (γ i) := ⟨by
    change ((fairWords (d i)).map (readKey (C i))) univ = 1
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,Set.preimage_univ,
      measure_univ]⟩
  have hB (i : Nat) : κ (B i) ≤ ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞) := by
    have : Countable (ChainKey (C i)) := (readKey_surjective (C i)).countable
    let V := {k : ChainKey (C i) | ¬isPairedKey k}
    have hV : MeasurableSet V := V.to_countable.measurableSet
    have eq : κ (B i) = γ i V := by
      change κ ((fun a => a i) ⁻¹' V) = γ i V
      rw [← Measure.map_apply (measurable_pi_apply i) hV,Measure.infinitePi_map_eval]
    rw [eq]
    change ((fairWords (d i)).map (readKey (C i))) V ≤ _
    rw [Measure.map_apply (measurable_of_countable _) hV]
    refine (measure_mono ?_).trans (lastThree_fair_probability_le (C i))
    exact fun w hw => singleton_key_in_exception (C i) w hw
  have hsum : (∑' i, κ (B i)) ≠ ∞ := ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hB)
  filter_upwards [ae_eventually_notMem hsum] with a ha
  have hn : ∀ᶠ i in atTop, a ∉ B i := ha
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 hn
  intro n
  exact ⟨max n k,le_max_left _ _,not_not.mp (hk _ (le_max_right _ _))⟩

theorem read_actual_fair_donors_of_summable (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞) :
    (Measure.infinitePi (fun i => fairWords (d i))).map (readActualDonors d C) =
      (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : FairDonorSlot => fairDigit)) :=
  read_actual_fair_donors d C (almost_all_paired_keys d C hs)

theorem fair_cube_eventual_order (d : Nat → Nat)
    (C : (i : Nat) → BooleanChains (d i))
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞)
    (read : (∀ i, Fin (d i) → Bool) → Nat → Bool) :
    ∀ᵐ w ∂(Measure.infinitePi (fun i => fairWords (d i))),
      ∀ᶠ i in atTop, ∀ j, bitRank (w i j) ≤ bitRank (advanceWordWithBit (C i) (w i) (read w i) j) := by
  let μ := Measure.infinitePi (fun i => fairWords (d i))
  let B := fun (i : Nat) => {w : ∀ j, Fin (d j) → Bool |
    (C i).size ((C i).code.symm (w i)).1 ≤ ((C i).code.symm (w i)).2.val+3}
  have hB (i : Nat) : μ (B i) ≤ ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞) := by
    let V := {v : Fin (d i) → Bool |
      (C i).size ((C i).code.symm v).1 ≤ ((C i).code.symm v).2.val+3}
    have hV : MeasurableSet V := V.toFinite.measurableSet
    change μ ((fun w => w i) ⁻¹' V) ≤ _
    rw [← Measure.map_apply (measurable_pi_apply i) hV,Measure.infinitePi_map_eval]
    exact lastThree_fair_probability_le (C i)
  have hsum : (∑' i, μ (B i)) ≠ ∞ := ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hB)
  filter_upwards [ae_eventually_notMem hsum] with w hw
  have hn : ∀ᶠ i in atTop, w ∉ B i := hw
  filter_upwards [hn] with i hi
  exact word_dominates_outside_last_three (C i) (w i) (read w i) hi

theorem read_actual_fair_donors_sparse
    (C : (i : Nat) → BooleanChains (sparseFairLength i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    (Measure.infinitePi (fun i => fairWords (sparseFairLength i))).map
      (readActualDonors sparseFairLength C) =
      (Measure.infinitePi (fun i => (fairWords (sparseFairLength i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : FairDonorSlot => fairDigit)) :=
  read_actual_fair_donors_of_summable sparseFairLength C sparseFair_summable

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

def advanceKey {n : Nat} (C : BooleanChains n) : Equiv.Perm (ChainKey C) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun c => finRotate (C.size c / 2))
    (Equiv.refl _)

theorem readKey_wordSample {n : Nat} (C : BooleanChains n) (k : ChainKey C) (b : Bool) :
    readKey C (wordSample C k b) = k := by
  rcases k with ⟨c,j⟩|⟨c,j⟩
  · exact readKey_pairedWord C c j b
  · exact readKey_singleWord C c j

theorem advanceWord_wordSample {n : Nat} (C : BooleanChains n) (k : ChainKey C) (b : Bool) :
    advanceWord C (wordSample C k b) = wordSample C (advanceKey C k) b := by
  rcases k with ⟨c,j⟩|⟨c,j⟩
  · change advanceWord C (C.code ⟨c,joinPairPositions (C.size c) (.inl (j,b))⟩) =
      C.code ⟨c,joinPairPositions (C.size c) (.inl (finRotate _ j,b))⟩
    rw [advanceWord]
    change C.code ((Equiv.sigmaCongrRight fun c => advancePairPositions (C.size c))
      (C.code.symm (C.code ⟨c,joinPairPositions (C.size c) (.inl (j,b))⟩))) = _
    rw [C.code.symm_apply_apply]
    change C.code ⟨c,advancePairPositions (C.size c)
      (joinPairPositions (C.size c) (.inl (j,b)))⟩ = _
    rw [advancePair_inl]
  · change advanceWord C (C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩) =
      C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩
    rw [advanceWord]
    change C.code ((Equiv.sigmaCongrRight fun c => advancePairPositions (C.size c))
      (C.code.symm (C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩))) = _
    rw [C.code.symm_apply_apply]
    change C.code ⟨c,advancePairPositions (C.size c)
      (joinPairPositions (C.size c) (.inr j))⟩ = _
    rw [advancePair_inr]

theorem readKey_advanceWord {n : Nat} (C : BooleanChains n) (w : Fin n → Bool) :
    readKey C (advanceWord C w) = advanceKey C (readKey C w) := by
  conv_lhs => rw [← sample_readKeyBit C w false,advanceWord_wordSample,readKey_wordSample]

theorem advanceKey_preserves_law {n : Nat} [MeasurableSpace (Fin n → Bool)]
    [MeasurableSingletonClass (Fin n → Bool)] (C : BooleanChains n)
    [MeasurableSpace (ChainKey C)] [MeasurableSingletonClass (ChainKey C)] :
    ((uniformOn (univ : Set (Fin n → Bool))).map (readKey C)).map (advanceKey C) =
      (uniformOn (univ : Set (Fin n → Bool))).map (readKey C) := by
  have : Countable (ChainKey C) := (readKey_surjective C).countable
  have hr := measurable_of_countable (readKey C)
  have hk := measurable_of_countable (advanceKey C)
  have hw := measurable_of_countable (advanceWord C)
  rw [Measure.map_map hk hr,
    show advanceKey C ∘ readKey C = readKey C ∘ advanceWord C from
      funext fun w => (readKey_advanceWord C w).symm,
    ← Measure.map_map hr hw,advanceWord_preserves_uniform]

theorem advanceWordWithBit_wordSample {n : Nat} (C : BooleanChains n)
    (k : ChainKey C) (a b : Bool) :
    advanceWordWithBit C (wordSample C k a) b = wordSample C (advanceKey C k) b := by
  rcases k with ⟨c,j⟩|⟨c,j⟩
  · change advanceWordWithBit C (C.code ⟨c,joinPairPositions (C.size c) (.inl (j,a))⟩) b =
      C.code ⟨c,joinPairPositions (C.size c) (.inl (finRotate _ j,b))⟩
    unfold advanceWordWithBit
    rw [C.code.symm_apply_apply]
    dsimp only
    rw [splitPairPositions_join]
  · change advanceWordWithBit C (C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩) b =
      C.code ⟨c,joinPairPositions (C.size c) (.inr j)⟩
    unfold advanceWordWithBit
    rw [C.code.symm_apply_apply]
    dsimp only
    rw [splitPairPositions_join]

theorem advanceWordWithBit_eq_wordSample {n : Nat} (C : BooleanChains n)
    (w : Fin n → Bool) (b : Bool) :
    advanceWordWithBit C w b = wordSample C (advanceKey C (readKey C w)) b := by
  conv_lhs => rw [← sample_readKeyBit C w false,advanceWordWithBit_wordSample]

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

theorem wordSample_exact_law {n : Nat} (C : BooleanChains n)
    [MeasurableSpace (ChainKey C)] [MeasurableSingletonClass (ChainKey C)] :
    (((fairWords n).map (readKey C)).prod fairDigit).map
      (fun x => wordSample C x.1 x.2) = fairWords n := by
  have : Countable (ChainKey C) := (readKey_surjective C).countable
  have hs : Measurable (fun x : ChainKey C × Bool => wordSample C x.1 x.2) :=
    measurable_of_countable _
  have hr : Measurable (readKeyBit C) := measurable_of_countable _
  have hl : ((fairWords n).prod fairDigit).map (readKeyBit C) =
      ((fairWords n).map (readKey C)).prod fairDigit := readKeyBit_map_uniform_exact C
  rw [← hl,Measure.map_map hs hr,
    show (fun x => wordSample C x.1 x.2) ∘ readKeyBit C = Prod.fst from
      funext fun w => sample_readKeyBit C w.1 w.2,
    measurePreserving_fst.map_eq]

theorem rebuild_stream_law (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    ((Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
      (Measure.infinitePi (fun _ : Nat => fairDigit))).map
        (fun x (i : Nat) => wordSample (C i) (advanceKey (C i) (x.1 i)) (x.2 i)) =
      Measure.infinitePi fun i => fairWords (d i) := by
  let μ := fun i => (fairWords (d i)).map (readKey (C i))
  let f (i : Nat) (x : ChainKey (C i) × Bool) :=
    wordSample (C i) (advanceKey (C i) x.1) x.2
  have hp (i : Nat) : IsProbabilityMeasure (μ i) := ⟨by
    change ((fairWords (d i)).map (readKey (C i))) univ = 1
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,Set.preimage_univ,
      measure_univ]⟩
  have hs (i : Nat) : Measurable (f i) := by
    have : Countable (ChainKey (C i)) := (readKey_surjective (C i)).countable
    exact measurable_of_countable _
  change (((Measure.infinitePi μ).prod (Measure.infinitePi (fun _ : Nat => fairDigit))).map
      ((fun z i => f i (z i)) ∘ zip)) = _
  have hg : Measurable (fun z : ∀ i, ChainKey (C i) × Bool => fun i => f i (z i)) :=
    Measurable.of_eval fun i => (hs i).comp (measurable_pi_apply i)
  rw [← Measure.map_map hg measurable_zip,infinitePi_map_zip,Measure.infinitePi_map_pi _ hs]
  congrm Measure.infinitePi (fun i => ?_)
  have : Countable (ChainKey (C i)) := (readKey_surjective (C i)).countable
  have hm := measurable_of_countable (advanceKey (C i))
  have hl := measurable_of_countable (fun x : ChainKey (C i) × Bool => wordSample (C i) x.1 x.2)
  change ((μ i).prod fairDigit).map ((fun x : ChainKey (C i) × Bool =>
    wordSample (C i) x.1 x.2) ∘ Prod.map (advanceKey (C i)) (id : Bool → Bool)) = _
  have hf : Measurable (Prod.map (advanceKey (C i)) (id : Bool → Bool)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  rw [← Measure.map_map hl hf,← Measure.map_prod_map _ _ hm measurable_id,Measure.map_id]
  change (((((uniformOn (univ : Set (Fin (d i) → Bool))).map (readKey (C i))).map
      (advanceKey (C i))).prod fairDigit).map (fun x => wordSample (C i) x.1 x.2)) = _
  rw [advanceKey_preserves_law]
  exact wordSample_exact_law (C i)

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

noncomputable def occurrenceRank {A : Type*} (p : A → Nat → Prop) (a : A) (j : Nat) : Nat :=
  firstAtLeast (fun a k => orderedRead p a k = j) a 0

theorem occurrenceRank_correct {A : Type*} (p : A → Nat → Prop) (a : A) {j : Nat}
    (h : p a j) : orderedRead p a (occurrenceRank p a j) = j :=
  firstAtLeast_hits (fun a k => orderedRead p a k = j) a 0 (by
    obtain ⟨k,hk⟩ := orderedRead_covers p a j h
    exact ⟨k,Nat.zero_le _,hk⟩)

theorem measurable_occurrenceRank {A : Type*} [MeasurableSpace A] (p : A → Nat → Prop)
    (hp : ∀ j, MeasurableSet {a | p a j}) (j : Nat) :
    Measurable (fun a => occurrenceRank p a j) := by
  apply measurable_firstAtLeast
  intro k
  exact (measurable_orderedRead p hp k) (measurableSet_singleton j)

noncomputable def useSlot {A : Type*} (p : A → Nat → Prop) (a : A)
    (z : Nat × Bool) : FairDonorSlot :=
  if z.2 then .inr (.inr z.1)
  else if p a z.1 then .inl (occurrenceRank p a z.1)
  else .inr (.inl (z.1,0))

theorem useSlot_injective {A : Type*} (p : A → Nat → Prop) (a : A) :
    Function.Injective (useSlot p a) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ e
  cases b <;> cases c
  · by_cases hj : p a j <;> by_cases hk : p a k <;> simp [useSlot,hj,hk] at e
    · rw [← occurrenceRank_correct p a hj,← occurrenceRank_correct p a hk,e]
    · exact congrArg (fun i => (i,false)) e
  · by_cases h : p a j <;> simp [useSlot,h] at e
  · by_cases h : p a k <;> simp [useSlot,h] at e
  · simpa [useSlot] using e

theorem measurable_useSlot {A : Type*} [MeasurableSpace A] (p : A → Nat → Prop)
    (hp : ∀ j, MeasurableSet {a | p a j}) (z : Nat × Bool) :
    Measurable (fun a => fairReadAddress (useSlot p a z)) := by
  rcases z with ⟨j,b⟩
  cases b
  · have e : (fun a => fairReadAddress (useSlot p a (j,false))) =
        (fun a => if p a j then fairReadAddress (.inl (occurrenceRank p a j)) else
          fairReadAddress (.inr (.inl (j,0)))) := by
      funext a; by_cases h : p a j <;> simp [useSlot,h]
    rw [e]
    have hRead : Measurable (fun a => fairReadAddress (.inl (occurrenceRank p a j))) :=
      (measurable_from_nat (f := fun k : Nat => fairReadAddress (.inl k))).comp
        (measurable_occurrenceRank p hp j)
    exact hRead.ite (hp j) measurable_const
  · exact measurable_const

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

omit [MeasurableSingletonClass Bool] in

theorem fair_double_stream_law :
    (Measure.infinitePi (fun _ : Nat × Bool => fairDigit)).map
      (fun x => ((fun i : Nat => x (i,false)), (fun i : Nat => x (i,true)))) =
      (Measure.infinitePi (fun _ : Nat => fairDigit)).prod
        (Measure.infinitePi (fun _ : Nat => fairDigit)) := by
  let castPair : (Bool → Bool) → Bool × Bool := fun x => (x false,x true)
  have hPair : Measurable castPair := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  have hRow : (Measure.infinitePi (fun _ : Bool => fairDigit)).map castPair =
      fairDigit.prod fairDigit := by
    symm
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.map_apply hPair (hs.prod ht)]
    have es : castPair ⁻¹' (s ×ˢ t) = Set.univ.pi (fun b : Bool => if b then t else s) := by
      ext x
      change (x false ∈ s ∧ x true ∈ t) ↔ ∀ b : Bool, b ∈ Set.univ →
        x b ∈ (if b then t else s)
      constructor
      · intro h b _; cases b
        · exact h.1
        · exact h.2
      · intro h; exact ⟨h false (mem_univ _),h true (mem_univ _)⟩
    rw [es,Measure.infinitePi_pi_univ _ (by intro b; cases b <;> simp [hs,ht]),
      tprod_fintype]
    rw [Fintype.prod_bool]
    simp [mul_comm]
  have hM : Measurable (fun z : Nat → (Bool → Bool) => fun i => castPair (z i)) :=
    Measurable.of_eval fun i => hPair.comp (measurable_pi_apply i)
  change (Measure.infinitePi (fun _ : Nat × Bool => fairDigit)).map
    (unzip ∘ (fun z (i : Nat) => castPair (z i)) ∘ MeasurableEquiv.curry Nat Bool Bool) = _
  rw [show unzip ∘ (fun z (i : Nat) => castPair (z i)) ∘ MeasurableEquiv.curry Nat Bool Bool =
      unzip ∘ ((fun z (i : Nat) => castPair (z i)) ∘ MeasurableEquiv.curry Nat Bool Bool) from rfl,
    ← Measure.map_map measurable_unzip (hM.comp (MeasurableEquiv.curry Nat Bool Bool).measurable),
    ← Measure.map_map hM (MeasurableEquiv.curry Nat Bool Bool).measurable,
    Measure.infinitePi_map_curry (fun (_ : Nat) (_ : Bool) => fairDigit),
    Measure.infinitePi_map_pi _ (fun _ => hPair)]
  simp only [hRow,infinitePi_map_unzip]

noncomputable def readFairPair (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) : (∀ i, ChainKey (C i)) × (Nat × Bool → Bool) :=
  let a := fun i => readKey (C i) (w i)
  (a,fun z =>
    let i := physicalDonorAddress C a (useSlot (fun a j => isPairedKey (a j)) a z)
    wordOrientation (C i) (w i) false)

theorem measurable_readFairPair (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (readFairPair d C) := by
  let K := ∀ i, ChainKey (C i)
  let W := ∀ i, Fin (d i) → Bool
  have hP (j : Nat) : MeasurableSet {a : K | isPairedKey (a j)} := by
    have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
    exact ({z : ChainKey (C j) | isPairedKey z}.to_countable.measurableSet).preimage
      (measurable_pi_apply j)
  have hk : Measurable (fun w : W => fun j => readKey (C j) (w j)) :=
    Measurable.of_eval fun j => (measurable_of_countable (readKey (C j))).comp (measurable_pi_apply j)
  have ho : Measurable (fun w : W => fun j => wordOrientation (C j) (w j) false) :=
    Measurable.of_eval fun j => (measurable_of_countable
      (fun w : Fin (d j) → Bool => wordOrientation (C j) w false)).comp (measurable_pi_apply j)
  let r : K → Nat × Bool → Nat :=
    fun a z => physicalDonorAddress C a (useSlot (fun a j => isPairedKey (a j)) a z)
  have hr (z : Nat × Bool) : Measurable fun a => r a z := by
    let p : K → Nat → Prop := fun a j => isPairedKey (a j)
    have e : Measurable (fun x : K × Nat => orderedRead p x.1 x.2) :=
      measurable_from_prod_countable_left fun j => measurable_orderedRead p hP j
    exact e.comp (measurable_id.prodMk (measurable_useSlot p hP z))
  exact (measurable_fst.prodMk (measurable_reindex_product r hr)).comp (hk.prodMk ho)

theorem readFairPair_exact_law (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞) :
    (Measure.infinitePi (fun i => fairWords (d i))).map (readFairPair d C) =
      (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : Nat × Bool => fairDigit)) := by
  let K := ∀ i, ChainKey (C i)
  let p : K → Nat → Prop := fun a j => isPairedKey (a j)
  have hP (j : Nat) : MeasurableSet {a | p a j} := by
    have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
    exact ({z : ChainKey (C j) | isPairedKey z}.to_countable.measurableSet).preimage
      (measurable_pi_apply j)
  let r : K → Nat × Bool → Nat :=
    fun a z => physicalDonorAddress C a (useSlot p a z)
  apply physical_paired_orientation_law d C r
  · intro z
    have e : Measurable (fun x : K × Nat => orderedRead p x.1 x.2) :=
      measurable_from_prod_countable_left fun j => measurable_orderedRead p hP j
    exact e.comp (measurable_id.prodMk (measurable_useSlot p hP z))
  · exact ae_of_all _ (fun a => (physicalDonorAddress_injective C a).comp (useSlot_injective p a))
  · filter_upwards [almost_all_paired_keys d C hs] with a ha
    exact fun z => orderedRead_hits p a ha (fairReadAddress (useSlot p a z))

noncomputable def fairWordOutput (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) : (∀ i, Fin (d i) → Bool) × (Nat → Bool) :=
  let x := readFairPair d C w
  (fun i => wordSample (C i) (advanceKey (C i) (x.1 i)) (x.2 (i,false)),
    fun i => x.2 (i,true))

theorem fair_word_forward_pair (d : Nat → Nat) (C : (i : Nat) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞) :
    Measurable (fairWordOutput d C) ∧
      (Measure.infinitePi (fun i => fairWords (d i))).map (fairWordOutput d C) =
        (Measure.infinitePi (fun i => fairWords (d i))).prod
          (Measure.infinitePi (fun _ : Nat => fairDigit)) ∧
      (∀ᵐ w ∂(Measure.infinitePi (fun i => fairWords (d i))),
        ∀ᶠ i in Filter.atTop, ∀ j, bitRank (w i j) ≤ bitRank ((fairWordOutput d C w).1 i j)) := by
  let K := ∀ i, ChainKey (C i)
  let W := ∀ i, Fin (d i) → Bool
  let B := Nat → Bool
  let D := Nat × Bool → Bool
  let read := readFairPair d C
  let κ := Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  let δ := Measure.infinitePi (fun _ : Nat × Bool => fairDigit)
  let μ := Measure.infinitePi (fun i => fairWords (d i))
  let split : D → B × B := fun x => ((fun i => x (i,false)),(fun i => x (i,true)))
  let build : K × B → W := fun x i => wordSample (C i) (advanceKey (C i) (x.1 i)) (x.2 i)
  have hRead : Measurable read := measurable_readFairPair d C
  have hSplit : Measurable split := by unfold split; fun_prop
  have hBuild : Measurable build := by
    apply Measurable.of_eval
    intro i
    have : Countable (ChainKey (C i)) := (readKey_surjective (C i)).countable
    let g : ChainKey (C i) × Bool → Fin (d i) → Bool :=
      fun x => wordSample (C i) (advanceKey (C i) x.1) x.2
    have hg : Measurable g := measurable_of_countable _
    have hm : Measurable (fun x : K × B => (x.1 i,x.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact hg.comp hm
  let asso := (MeasurableEquiv.prodAssoc : (K × B) × B ≃ᵐ K × (B × B)).symm
  have hAssemble : fairWordOutput d C =
      Prod.map build (id : B → B) ∘ asso ∘ Prod.map (id : K → K) split ∘ read := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hAssemble]
    exact (hBuild.prodMap measurable_id).comp
      (asso.measurable.comp ((measurable_id.prodMap hSplit).comp hRead))
  · change μ.map (fairWordOutput d C) = μ.prod β
    have hMap₁ : μ.map read = κ.prod δ := readFairPair_exact_law d C hs
    have hMap₂ : δ.map split = β.prod β := fair_double_stream_law
    have hMap₃ : ((κ.prod β).prod β).map (MeasurableEquiv.prodAssoc : (K × B) × B ≃ᵐ
        K × (B × B)) = κ.prod (β.prod β) := (measurePreserving_prodAssoc κ β β).map_eq
    have hRev : (κ.prod (β.prod β)).map asso = (κ.prod β).prod β := by
      rw [← hMap₃,Measure.map_map asso.measurable
        (MeasurableEquiv.prodAssoc : (K × B) × B ≃ᵐ K × (B × B)).measurable]
      exact Measure.map_id
    have hMap₄ : (κ.prod β).map build = μ := rebuild_stream_law d C
    have he : fairWordOutput d C =
        ((Prod.map build (id : B → B) ∘ asso) ∘ Prod.map (id : K → K) split) ∘ read := rfl
    rw [he,← Measure.map_map
      (((hBuild.prodMap measurable_id).comp asso.measurable).comp (measurable_id.prodMap hSplit))
      hRead,hMap₁,← Measure.map_map ((hBuild.prodMap measurable_id).comp asso.measurable)
      (measurable_id.prodMap hSplit),← Measure.map_prod_map _ _ measurable_id hSplit,
      Measure.map_id,hMap₂,← Measure.map_map (hBuild.prodMap measurable_id) asso.measurable,
      hRev,← Measure.map_prod_map _ _ hBuild measurable_id,Measure.map_id,hMap₄]
  · have h := fair_cube_eventual_order d C hs (fun w i => (readFairPair d C w).2 (i,false))
    refine h.mono fun w hw => hw.mono fun i hi j => ?_
    have he : (fairWordOutput d C w).1 i =
        advanceWordWithBit (C i) (w i) ((readFairPair d C w).2 (i,false)) :=
      (advanceWordWithBit_eq_wordSample _ _ _).symm
    rw [he]
    exact hi j

theorem forward_pair_sparse_fair_words :
    ∃ F : (∀ i : Nat, Fin (sparseFairLength i) → Bool) →
        (∀ i : Nat, Fin (sparseFairLength i) → Bool) × (Nat → Bool),
      Measurable F ∧
      (Measure.infinitePi (fun i => fairWords (sparseFairLength i))).map F =
        (Measure.infinitePi (fun i => fairWords (sparseFairLength i))).prod
          (Measure.infinitePi (fun _ : Nat => fairDigit)) ∧
      (∀ᵐ w ∂(Measure.infinitePi (fun i => fairWords (sparseFairLength i))),
        ∀ᶠ i in Filter.atTop, ∀ j, bitRank (w i j) ≤ bitRank ((F w).1 i j)) := by
  let C (i : Nat) := booleanSymmetricChains (sparseFairLength i)
  let M : (i : Nat) → MeasurableSpace (ChainKey (C i)) := fun _ => ⊤
  have hM (i : Nat) : MeasurableSingletonClass (ChainKey (C i)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  exact ⟨fairWordOutput sparseFairLength C,fair_word_forward_pair sparseFairLength C sparseFair_summable⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

abbrev SparseDigit := Σ i : Nat, Fin (sparseFairLength i)

noncomputable def sparseDigitAddress : Nat ≃ SparseDigit := by
  let f : Nat → SparseDigit := fun i => ⟨i,⟨0,by unfold sparseFairLength sparseHalfLength; positivity⟩⟩
  have : Infinite SparseDigit := Infinite.of_injective f (fun _ _ h => congrArg Sigma.fst h)
  exact Classical.choice nonempty_equiv_of_countable

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def cubeReassembly :
    (Nat → Bool) ≃ᵐ (∀ i : Nat, Fin (sparseFairLength i) → Bool) :=
  (MeasurableEquiv.piCongrLeft (fun _ : SparseDigit => Bool) sparseDigitAddress).trans
    (MeasurableEquiv.piCurry fun (i : Nat) (_ : Fin (sparseFairLength i)) => Bool)

theorem cubeReassembly_measurePreserving :
    MeasurePreserving cubeReassembly (Measure.infinitePi (fun _ : Nat => fairDigit))
      (Measure.infinitePi (fun i => fairWords (sparseFairLength i))) where
  measurable := cubeReassembly.measurable
  map_eq := by
    unfold cubeReassembly
    rw [MeasurableEquiv.coe_trans,← Measure.map_map
      (MeasurableEquiv.piCurry (fun (i : Nat) (_ : Fin (sparseFairLength i)) => Bool)).measurable
      (MeasurableEquiv.piCongrLeft (fun _ : SparseDigit => Bool) sparseDigitAddress).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : SparseDigit => fairDigit) sparseDigitAddress,
      Measure.infinitePi_map_piCurry (fun (i : Nat) (_ : Fin (sparseFairLength i)) => fairDigit)]
    congrm Measure.infinitePi (fun i => ?_)
    rw [Measure.infinitePi_eq_pi]
    exact (uniform_word_eq_pi (sparseFairLength i)).symm

theorem forward_pair_fair_bernoulli :
    ∃ F : (Nat → Bool) → (Nat → Bool) × (Nat → Bool),
      Measurable F ∧
      (Measure.infinitePi (fun _ : Nat => fairDigit)).map F =
        (Measure.infinitePi (fun _ : Nat => fairDigit)).prod
          (Measure.infinitePi (fun _ : Nat => fairDigit)) ∧
      (∀ᵐ w ∂(Measure.infinitePi (fun _ : Nat => fairDigit)),
        ∀ᶠ i in atTop, bitRank (w i) ≤ bitRank ((F w).1 i)) := by
  obtain ⟨G,hG,hLaw,hOrd⟩ := forward_pair_sparse_fair_words
  let E := cubeReassembly
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  let μ := Measure.infinitePi (fun i => fairWords (sparseFairLength i))
  have hE : MeasurePreserving E β μ := cubeReassembly_measurePreserving
  let F := Prod.map E.symm (id : (Nat → Bool) → (Nat → Bool)) ∘ G ∘ E
  refine ⟨F,(E.symm.measurable.prodMap measurable_id).comp (hG.comp E.measurable),?_,?_⟩
  · change β.map F = β.prod β
    have hF : F = (Prod.map E.symm (id : (Nat → Bool) → (Nat → Bool)) ∘ G) ∘ E := rfl
    rw [hF,← Measure.map_map ((E.symm.measurable.prodMap measurable_id).comp hG) E.measurable,
      hE.map_eq,← Measure.map_map (E.symm.measurable.prodMap measurable_id) hG,hLaw,
      ← Measure.map_prod_map _ _ E.symm.measurable measurable_id,Measure.map_id,hE.symm.map_eq]
  · have hBack : ∀ᵐ w ∂β, ∀ᶠ i in atTop, ∀ j,
        bitRank (E w i j) ≤ bitRank ((G (E w)).1 i j) := by
      refine ae_of_ae_map (μ := β) (p := fun w => ∀ᶠ i in atTop, ∀ j,
        bitRank (w i j) ≤ bitRank ((G w).1 i j)) E.measurable.aemeasurable ?_
      rwa [hE.map_eq]
    filter_upwards [hBack] with w hw
    have hw' : ∀ᶠ i in atTop, ∀ j, bitRank (E w i j) ≤ bitRank ((G (E w)).1 i j) := hw
    obtain ⟨k,hk⟩ := eventually_atTop.1 hw'
    let bad : Finset SparseDigit := (Finset.range k).sigma (fun _ => Finset.univ)
    obtain ⟨N,hN⟩ := (bad.finite_toSet.image sparseDigitAddress.symm).bddAbove
    apply eventually_atTop.2
    refine ⟨N+1,fun i hi => ?_⟩
    have hlarge : k ≤ (sparseDigitAddress i).1 := by
      by_contra! hlt
      have hm : sparseDigitAddress i ∈ bad := by
        simp [bad,hlt]
      have hmem : i ∈ sparseDigitAddress.symm '' (bad : Set SparseDigit) :=
        ⟨sparseDigitAddress i,hm,sparseDigitAddress.symm_apply_apply i⟩
      exact (Nat.not_succ_le_self _ (hi.trans (hN hmem)))
    have he (z : ∀ j : Nat, Fin (sparseFairLength j) → Bool) :
        E.symm z i = z (sparseDigitAddress i).1 (sparseDigitAddress i).2 := rfl
    change bitRank (w i) ≤ bitRank (E.symm (G (E w)).1 i)
    conv_lhs => rw [← E.symm_apply_apply w,he]
    rw [he]
    exact hk _ hlarge _

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

theorem fair_bernoulli_null_singletons :
    NullSingletonClass (Measure.infinitePi (fun _ : Nat => fairDigit)) := by
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  refine ⟨fun w => ?_⟩
  have h (n : Nat) : β {w} ≤ (2⁻¹ : ℝ≥0∞)^n := by
    let t (i : Nat) : Set Bool := {w i}
    refine (measure_mono (t := (↑(Finset.range n) : Set Nat).pi t) ?_).trans_eq ?_
    · intro w' hw'
      have ew : w' = w := hw'
      subst w'
      exact fun _ _ => rfl
    · rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (w i))]
      have e (i : Nat) : fairDigit (t i) = (2⁻¹ : ℝ≥0∞) := by
        simpa only [fairDigit,t,one_div,Fintype.card_bool,Nat.cast_ofNat] using uniformOn_singleton_mass (w i)
      change (∏ i ∈ Finset.range n, fairDigit (t i)) = (2⁻¹ : ℝ≥0∞)^n
      simp only [e,Finset.prod_const,Finset.card_range]
  exact nonpos_iff_eq_zero.1 <| le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one) h

theorem forward_pair_fair_bernoulli_uniform_real :
    ∃ F : (Nat → Bool) → (Nat → Bool) × ℝ,
      Measurable F ∧
      (Measure.infinitePi (fun _ : Nat => fairDigit)).map F =
        (Measure.infinitePi (fun _ : Nat => fairDigit)).prod ConditionalRead.uniformReal ∧
      (∀ᵐ w ∂(Measure.infinitePi (fun _ : Nat => fairDigit)),
        ∀ᶠ i in atTop, bitRank (w i) ≤ bitRank ((F w).1 i)) := by
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  have hβ : NullSingletonClass β := fair_bernoulli_null_singletons
  obtain ⟨U,hU,hULaw⟩ := ConditionalRead.exists_uniform_read β
  obtain ⟨G,hG,hGLaw,hGOrder⟩ := forward_pair_fair_bernoulli
  let F := Prod.map (id : (Nat → Bool) → (Nat → Bool)) U ∘ G
  refine ⟨F,(measurable_id.prodMap hU).comp hG,?_,hGOrder⟩
  rw [← Measure.map_map (measurable_id.prodMap hU) hG,hGLaw,
    ← Measure.map_prod_map _ _ measurable_id hU,Measure.map_id,hULaw]

noncomputable def twoPointRead (b : Nat → ℝ) (x : Nat → ℝ) (i : Nat) : Bool := decide (x i = b i)

def twoPointWrite (a b : Nat → ℝ) (w : Nat → Bool) (i : Nat) : ℝ :=
  if w i then b i else a i

theorem measurable_twoPointRead (b : Nat → ℝ) : Measurable (twoPointRead b) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  change MeasurableSet {x : Nat → ℝ | decide (x i = b i) = true}
  have he : Measurable (fun x : Nat → ℝ => x i) := measurable_pi_apply i
  simp only [decide_eq_true_eq]
  change MeasurableSet ((fun x : Nat → ℝ => x i) ⁻¹' {b i})
  exact he (measurableSet_singleton (b i))

theorem measurable_twoPointWrite (a b : Nat → ℝ) : Measurable (twoPointWrite a b) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_of_countable (fun w : Bool => if w then b i else a i)).comp
    (measurable_pi_apply i)

theorem twoPointRead_write (a b : Nat → ℝ) (h : ∀ i, a i < b i) (w : Nat → Bool) :
    twoPointRead b (twoPointWrite a b w) = w := by
  funext i
  unfold twoPointRead twoPointWrite
  cases w i <;> simp [(h i).ne]

noncomputable def fairTwoPoint (a b : ℝ) : Measure ℝ :=
  fairDigit.map (fun w : Bool => if w then b else a)

instance instProbFairTwoPoint (a b : ℝ) : IsProbabilityMeasure (fairTwoPoint a b) :=
  ⟨by rw [fairTwoPoint,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem fairTwoPoint_atoms (a b : ℝ) :
    fairTwoPoint a b = (1/2 : ℝ≥0∞) • Measure.dirac a + (1/2 : ℝ≥0∞) • Measure.dirac b := by
  have e : fairDigit = (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true := by
    apply Measure.ext_of_singleton
    intro w
    have hw : fairDigit {w} = (1/2 : ℝ≥0∞) := uniformOn_singleton_mass w
    rw [hw]
    cases w <;> simp [Measure.dirac_apply']
  let f : Bool → ℝ := fun w => if w then b else a
  have hf : Measurable f := measurable_of_countable _
  change fairDigit.map f = _
  rw [e,Measure.map_add _ _ hf,Measure.map_smul,Measure.map_smul,
    Measure.map_dirac' hf false,Measure.map_dirac' hf true] <;> first | rfl | exact hf.aemeasurable

theorem forward_pair_fair_twoPoint_real (a b : Nat → ℝ) (hab : ∀ i, a i < b i) :
    ∃ F : (Nat → ℝ) → (Nat → ℝ) × ℝ, Measurable F ∧
      (Measure.infinitePi (fun i => fairTwoPoint (a i) (b i))).map F =
        (Measure.infinitePi (fun i => fairTwoPoint (a i) (b i))).prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂(Measure.infinitePi (fun i => fairTwoPoint (a i) (b i))),
        ∀ᶠ i in atTop, x i ≤ (F x).1 i) := by
  obtain ⟨G,hG,hGLaw,hOrd⟩ := forward_pair_fair_bernoulli_uniform_real
  let β := Measure.infinitePi (fun _ : Nat => fairDigit)
  let μ := Measure.infinitePi (fun i => fairTwoPoint (a i) (b i))
  let enc := twoPointWrite a b
  let dec := twoPointRead b
  have henc : Measurable enc := measurable_twoPointWrite a b
  have hdec : Measurable dec := measurable_twoPointRead b
  have hcomp : dec ∘ enc = id := funext (twoPointRead_write a b hab)
  have hencLaw : β.map enc = μ := by
    change β.map (fun w (i : Nat) => (fun g : Bool => if g then b i else a i) (w i)) = μ
    exact Measure.infinitePi_map_pi _ (fun i => measurable_of_countable
      (fun g : Bool => if g then b i else a i))
  have hdecLaw : μ.map dec = β := by
    rw [← hencLaw,Measure.map_map hdec henc,hcomp,Measure.map_id]
  let F := Prod.map enc (id : ℝ → ℝ) ∘ G ∘ dec
  have hF : Measurable F := (henc.prodMap measurable_id).comp (hG.comp hdec)
  refine ⟨F,hF,?_,?_⟩
  · change μ.map F = μ.prod ConditionalRead.uniformReal
    have he : F = (Prod.map enc (id : ℝ → ℝ) ∘ G) ∘ dec := rfl
    rw [he,← Measure.map_map ((henc.prodMap measurable_id).comp hG) hdec,
      hdecLaw,← Measure.map_map (henc.prodMap measurable_id) hG,hGLaw,
      ← Measure.map_prod_map _ _ henc measurable_id,Measure.map_id,hencLaw]
  · change ∀ᵐ x ∂μ, ∀ᶠ i in atTop, x i ≤ (F x).1 i
    have hevt : MeasurableSet {x | ∀ᶠ i in atTop, x i ≤ (F x).1 i} := by
      have hEq : {x | ∀ᶠ i in atTop, x i ≤ (F x).1 i} =
          ⋃ n : Nat, ⋂ i : {j : Nat // n ≤ j}, {x | x i.1 ≤ (F x).1 i.1} := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,eventually_atTop]
        exact ⟨fun ⟨n,hn⟩ => ⟨n,fun i => hn i.1 i.2⟩,
          fun ⟨n,hn⟩ => ⟨n,fun i hi => hn ⟨i,hi⟩⟩⟩
      rw [hEq]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
        measurableSet_le (measurable_pi_apply i.1)
          ((measurable_pi_apply i.1).comp (measurable_fst.comp hF))
    rw [← hencLaw,ae_map_iff henc.aemeasurable hevt]
    filter_upwards [hOrd] with w hw
    have hw' : ∀ᶠ i in atTop, bitRank (w i) ≤ bitRank ((G w).1 i) := hw
    filter_upwards [hw'] with i hi
    have hd : dec (enc w) = w := twoPointRead_write a b hab w
    change enc w i ≤ enc ((G (dec (enc w))).1) i
    rw [hd]
    change (if w i then b i else a i) ≤ (if (G w).1 i then b i else a i)
    cases e : w i <;> cases f : (G w).1 i <;> simp [e,f,bitRank] at hi ⊢
    exact (hab i).le

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem positive_nat_factor_two (n : ℕ) (hn : 0 < n) :
    ∃ j k : ℕ, n = 2^j * (2*k+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n % 2 = 0
    · have hk : 0 < n/2 := by omega
      obtain ⟨j,k,hjk⟩ := ih (n/2) (by omega) hk
      refine ⟨j+1,k,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2^(j+1)*(2*k+1) := by rw [hjk,pow_succ]; ac_rfl
    · exact ⟨0,n/2,by simp only [pow_zero,one_mul]; omega⟩

def completeFairAddress : FairDonorSlot ⊕ Option ℕ → ℕ
  | .inl s => fairReadAddress s
  | .inr none => 3
  | .inr (some k) => 4*k+1

theorem named_and_unused_disjoint (a : FairDonorSlot) (b : Option ℕ) :
    completeFairAddress (.inl a) ≠ completeFairAddress (.inr b) := by
  intro h
  cases b with
  | none =>
    rcases a with i|⟨j,k⟩|i
    · change 2*i = 3 at h
      omega
    · change 2*(4*2^j*(2*k+1)+1)+1 = 3 at h
      rw [Nat.mul_assoc 4] at h
      have hp : 0 < 2^j*(2*k+1) := Nat.mul_pos (pow_pos (by decide) _) (by omega)
      omega
    · change 2*(4*i+3)+1 = 3 at h
      omega
  | some z =>
    rcases a with i|⟨j,k⟩|i
    · change 2*i = 4*z+1 at h
      omega
    · change 2*(4*2^j*(2*k+1)+1)+1 = 4*z+1 at h
      rw [Nat.mul_assoc 4] at h
      omega
    · change 2*(4*i+3)+1 = 4*z+1 at h
      omega

theorem completeFairAddress_injective : Function.Injective completeFairAddress := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (fairReadAddress_injective h)
  · exact (named_and_unused_disjoint a b h).elim
  · exact (named_and_unused_disjoint b a h.symm).elim
  · apply congrArg Sum.inr
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        change 3 = 4*j+1 at h
        omega
    | some i =>
      cases b with
      | none =>
        change 4*i+1 = 3 at h
        omega
      | some j =>
        change 4*i+1 = 4*j+1 at h
        exact congrArg some (by omega : i = j)

theorem completeFairAddress_surjective : Function.Surjective completeFairAddress := by
  intro i
  by_cases hi : i % 2 = 0
  · exact ⟨.inl (.inl (i/2)),by simp only [completeFairAddress,fairReadAddress]; omega⟩
  let q := i/2
  have hform : i = 2*q+1 := by dsimp [q]; omega
  by_cases hq : q % 2 = 0
  · exact ⟨.inr (.some (q/2)),by simp only [completeFairAddress]; omega⟩
  by_cases h3 : q % 4 = 3
  · exact ⟨.inl (.inr (.inr (q/4))),by
      simp only [completeFairAddress,fairReadAddress,donorAddress]; omega⟩
  by_cases h1 : q = 1
  · exact ⟨.inr .none,by simp only [completeFairAddress]; omega⟩
  have hp : 0 < q/4 := by omega
  obtain ⟨j,k,hjk⟩ := positive_nat_factor_two (q/4) hp
  have hq' : q = 4*(q/4)+1 := by omega
  refine ⟨.inl (.inr (.inl (j,k))),?_⟩
  simp only [completeFairAddress,fairReadAddress,donorAddress,Nat.mul_assoc]
  exact (congrArg (fun n => 2*(4*n+1)+1) hjk.symm).trans (by omega)

noncomputable def completeFairAddressEquiv : (FairDonorSlot ⊕ Option ℕ) ≃ ℕ :=
  Equiv.ofBijective completeFairAddress ⟨completeFairAddress_injective,completeFairAddress_surjective⟩

noncomputable def completePhysicalAddress {d : ℕ → ℕ}
    (C : (i : ℕ) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (s : FairDonorSlot ⊕ Option ℕ) : ℕ :=
  orderedRead (fun a j => isPairedKey (a j)) a (completeFairAddress s)

theorem completePhysicalAddress_later {d : ℕ → ℕ}
    (C : (i : ℕ) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (j k : ℕ) : j < completePhysicalAddress C a (.inl (.inr (.inl (j,k)))) :=
  physicalDonorAddress_later C a j k

theorem completePhysicalAddress_hits {d : ℕ → ℕ}
    (C : (i : ℕ) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (j : ℕ) (hj : isPairedKey (a j)) :
    ∃ s, completePhysicalAddress C a s = j := by
  obtain ⟨r,hr⟩ := orderedRead_covers (fun a j => isPairedKey (a j)) a j hj
  obtain ⟨s,rfl⟩ := completeFairAddress_surjective r
  exact ⟨s,hr⟩

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def readCompletePhysicalDonors (d : ℕ → ℕ) (C : (i : ℕ) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) : (∀ i, ChainKey (C i)) × ((FairDonorSlot ⊕ Option ℕ) → Bool) :=
  let a := fun j => readKey (C j) (w j)
  (a,fun s =>
    let j := completePhysicalAddress C a s
    wordOrientation (C j) (w j) false)

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem measurable_completePhysicalAddress {d : ℕ → ℕ}
    (C : (i : ℕ) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] (s : FairDonorSlot ⊕ Option ℕ) :
    Measurable (fun a => completePhysicalAddress C a s) := by
  apply measurable_orderedRead
  intro j
  have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
  exact ({k : ChainKey (C j) | isPairedKey k}.to_countable.measurableSet).preimage
    (measurable_pi_apply j)

theorem read_complete_physical_donors_law (d : ℕ → ℕ)
    (C : (i : ℕ) → BooleanChains (d i)) [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (h : ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      ∀ n, ∃ j, n ≤ j ∧ isPairedKey (a j)) :
    (Measure.infinitePi (fun i => fairWords (d i))).map (readCompletePhysicalDonors d C) =
      (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
        (Measure.infinitePi (fun _ : FairDonorSlot ⊕ Option ℕ => fairDigit)) := by
  apply physical_paired_orientation_law d C (completePhysicalAddress C)
  · exact measurable_completePhysicalAddress C
  · exact ae_of_all _ fun a => ((orderedRead_strictMono _ a).injective).comp
      completeFairAddress_injective
  · filter_upwards [h] with a ha
    exact fun s => orderedRead_hits (fun z j => isPairedKey (z j)) a ha (completeFairAddress s)

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def pairedCompleteSlot {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (a : ∀ i, ChainKey (C i)) (j : ℕ) : FairDonorSlot ⊕ Option ℕ :=
  completeFairAddressEquiv.symm (occurrenceRank (fun a k => isPairedKey (a k)) a j)

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem pairedCompleteSlot_correct {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (a : ∀ i, ChainKey (C i)) (j : ℕ) (hj : isPairedKey (a j)) :
    completePhysicalAddress C a (pairedCompleteSlot C a j) = j := by
  change orderedRead (fun a k => isPairedKey (a k)) a
    (completeFairAddressEquiv (completeFairAddressEquiv.symm
      (occurrenceRank (fun a k => isPairedKey (a k)) a j))) = j
  rw [Equiv.apply_symm_apply]
  exact occurrenceRank_correct (fun a k => isPairedKey (a k)) a hj

noncomputable def rebuildOldWord {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (p : (∀ i, ChainKey (C i)) × ((FairDonorSlot ⊕ Option ℕ) → Bool)) (j : ℕ) :
    Fin (d j) → Bool :=
  wordSample (C j) (p.1 j)
    (if isPairedKey (p.1 j) then p.2 (pairedCompleteSlot C p.1 j) else false)

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem rebuild_all_original_words {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (w : (i : ℕ) → Fin (d i) → Bool) :
    rebuildOldWord C (readCompletePhysicalDonors d C w) = w := by
  funext j
  let a := fun i => readKey (C i) (w i)
  change wordSample (C j) (a j)
    (if isPairedKey (a j) then wordOrientation (C (completePhysicalAddress C a (pairedCompleteSlot C a j)))
      (w (completePhysicalAddress C a (pairedCompleteSlot C a j))) false else false) = w j
  by_cases hj : isPairedKey (a j)
  · rw [ite_eq_left hj,pairedCompleteSlot_correct C a j hj]
    exact sample_readKeyBit (C j) (w j) false
  · rw [ite_eq_right hj]
    have he := sample_readKeyBit (C j) (w j) false
    change wordSample (C j) (a j) (wordOrientation (C j) (w j) false) = w j at he
    cases e : a j with
    | inl k =>
      rw [e] at hj
      exact (hj trivial).elim
    | inr k =>
      rw [e] at he
      exact he

def permittedOldWordRead (j : ℕ) : FairDonorSlot ⊕ Option ℕ → Prop
  | .inl (.inr (.inl (i,_))) => i < j
  | _ => True

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem old_word_reads_only_earlier_donors {d : ℕ → ℕ}
    (C : (i : ℕ) → BooleanChains (d i)) (a : ∀ i, ChainKey (C i))
    (b b' : (FairDonorSlot ⊕ Option ℕ) → Bool) (j : ℕ)
    (h : ∀ s, permittedOldWordRead j s → b s = b' s) :
    rebuildOldWord C (a,b) j = rebuildOldWord C (a,b') j := by
  change wordSample (C j) (a j) (if isPairedKey (a j) then b (pairedCompleteSlot C a j) else false) =
    wordSample (C j) (a j) (if isPairedKey (a j) then b' (pairedCompleteSlot C a j) else false)
  by_cases hj : isPairedKey (a j)
  · rw [ite_eq_left hj,ite_eq_left hj,h]
    have hr := pairedCompleteSlot_correct C a j hj
    generalize he : pairedCompleteSlot C a j = s at hr ⊢
    rcases s with (k|⟨i,k⟩|k)|k
    · trivial
    · exact (completePhysicalAddress_later C a i k).trans_le hr.le
    · trivial
    · trivial
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem measurable_readCompletePhysicalDonors (d : ℕ → ℕ) (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))] [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (readCompletePhysicalDonors d C) := by
  have hk : Measurable fun w : ∀ i, Fin (d i) → Bool => fun j => readKey (C j) (w j) :=
    Measurable.of_eval fun j => (measurable_of_countable (readKey (C j))).comp (measurable_pi_apply j)
  have ho : Measurable (fun w : ∀ i, Fin (d i) → Bool =>
      fun j => wordOrientation (C j) (w j) false) :=
    Measurable.of_eval fun j => (measurable_of_countable (fun w : Fin (d j) → Bool =>
      wordOrientation (C j) w false)).comp (measurable_pi_apply j)
  have hread := measurable_reindex_product (B := Bool) (completePhysicalAddress C)
    (measurable_completePhysicalAddress C)
  exact (measurable_fst.prodMk hread).comp (hk.prodMk ho)

theorem measurable_rebuildOldWord (d : ℕ → ℕ) (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))] [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (rebuildOldWord C) := by
  let K := ∀ i, ChainKey (C i)
  let D := FairDonorSlot ⊕ Option ℕ
  let dMS : MeasurableSpace D := ⊤
  have dSC : MeasurableSingletonClass D := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let p (a : K) (j : ℕ) := isPairedKey (a j)
  have hp (j : ℕ) : MeasurableSet {a | p a j} := by
    have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
    exact ({x : ChainKey (C j) | isPairedKey x}.to_countable.measurableSet).preimage
      (measurable_pi_apply j)
  have hSlot (j : ℕ) : Measurable (fun a : K => pairedCompleteSlot C a j) := by
    apply (measurable_from_nat (f := completeFairAddressEquiv.symm)).comp
    exact measurable_occurrenceRank p hp j
  let pick (j : ℕ) (z : K × (D → Bool)) := z.2 (pairedCompleteSlot C z.1 j)
  have hPick (j : ℕ) : Measurable (pick j) := by
    have hRead : Measurable (fun v : (D → Bool) × D => v.1 v.2) :=
      measurable_from_prod_countable_left fun s => measurable_pi_apply s
    exact hRead.comp (measurable_snd.prodMk ((hSlot j).comp measurable_fst))
  apply Measurable.of_eval
  intro j
  have hChoice : Measurable (fun z : K × (D → Bool) =>
      if p z.1 j then pick j z else false) :=
    (hPick j).ite (measurable_fst (hp j)) measurable_const
  have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
  have hWord : Measurable (fun z : ChainKey (C j) × Bool => wordSample (C j) z.1 z.2) :=
    measurable_of_countable _
  exact hWord.comp (((measurable_pi_apply j).comp measurable_fst).prodMk hChoice)

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem infinitePi_sum_reassemble {I J : Type*} {X : I ⊕ J → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : I ⊕ J) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.infinitePi (fun i => μ (.inl i))).prod
      (Measure.infinitePi (fun i => μ (.inr i)))).map
        (MeasurableEquiv.sumPiEquivProdPi X).symm = Measure.infinitePi μ := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  let E := MeasurableEquiv.sumPiEquivProdPi X
  have hs : MeasurableSet (Set.pi (s : Set (I ⊕ J)) t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  have he : E.symm ⁻¹' Set.pi (s : Set (I ⊕ J)) t =
      Set.pi (s.toLeft : Set I) (fun i => t (.inl i)) ×ˢ
      Set.pi (s.toRight : Set J) (fun j => t (.inr j)) := by
    ext z
    simp only [mem_preimage,mem_prod,Set.mem_pi,Finset.mem_coe,Finset.mem_toLeft,Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun i hi => h (.inl i) hi,fun j hj => h (.inr j) hj⟩
    · rintro ⟨h₁,h₂⟩ (i|j) h
      · exact h₁ i h
      · exact h₂ j h
  change ((Measure.infinitePi (fun i => μ (.inl i))).prod
    (Measure.infinitePi (fun i => μ (.inr i)))).map E.symm
      (Set.pi (s : Set (I ⊕ J)) t) = _
  rw [Measure.map_apply E.symm.measurable hs,he,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => ht (.inl i)),Measure.infinitePi_pi _ (fun j _ => ht (.inr j)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

theorem infinitePi_sum_split {I J : Type*} {X : I ⊕ J → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : I ⊕ J) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (MeasurableEquiv.sumPiEquivProdPi X) =
      (Measure.infinitePi (fun i => μ (.inl i))).prod
        (Measure.infinitePi (fun i => μ (.inr i))) := by
  let E := MeasurableEquiv.sumPiEquivProdPi X
  rw [← infinitePi_sum_reassemble μ,Measure.map_map E.measurable E.symm.measurable]
  have h : E ∘ E.symm = id := funext E.apply_symm_apply
  change Measure.map (E ∘ E.symm) _ = _
  rw [h,Measure.map_id]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

abbrev KeptWordSlot := (ℕ ⊕ ℕ) ⊕ Option ℕ
abbrev CompleteWordSlot := FairDonorSlot ⊕ Option ℕ

def donorSlotEquiv : KeptWordSlot ⊕ (ℕ × ℕ) ≃ CompleteWordSlot where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr k)) => .inl (.inr (.inr k))
    | .inl (.inr r) => .inr r
    | .inr (j,k) => .inl (.inr (.inl (j,k)))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr (.inl (j,k))) => .inr (j,k)
    | .inl (.inr (.inr k)) => .inl (.inl (.inr k))
    | .inr r => .inl (.inr r)
  left_inv := by rintro (((i|k)|r)|⟨j,k⟩) <;> rfl
  right_inv := by rintro ((i|⟨j,k⟩|k)|r) <;> rfl

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

def splitCompleteWordTape (r : CompleteWordSlot → Bool) :
    (KeptWordSlot → Bool) × (ℕ → ℕ → Bool) :=
  ((fun s => r (donorSlotEquiv (.inl s))),
    fun j k => r (donorSlotEquiv (.inr (j,k))))

def joinCompleteWordTape (r : (KeptWordSlot → Bool) × (ℕ → ℕ → Bool)) :
    CompleteWordSlot → Bool :=
  fun s => match donorSlotEquiv.symm s with
    | .inl b => r.1 b
    | .inr (j,k) => r.2 j k

omit [MeasurableSingletonClass Bool] in
theorem splitCompleteWordTape_measurable : Measurable splitCompleteWordTape := by
  exact (Measurable.of_eval fun s => measurable_pi_apply (donorSlotEquiv (.inl s))).prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun k =>
      measurable_pi_apply (donorSlotEquiv (.inr (j,k))))

omit [MeasurableSingletonClass Bool] in
theorem joinCompleteWordTape_measurable : Measurable joinCompleteWordTape := by
  apply Measurable.of_eval
  intro s
  unfold joinCompleteWordTape
  cases donorSlotEquiv.symm s with
  | inl t => exact (measurable_pi_apply t).comp measurable_fst
  | inr z => exact (measurable_pi_apply z.2).comp ((measurable_pi_apply z.1).comp measurable_snd)

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem joinCompleteWordTape_split (r : CompleteWordSlot → Bool) :
    joinCompleteWordTape (splitCompleteWordTape r) = r := by
  funext s
  have h := donorSlotEquiv.apply_symm_apply s
  unfold joinCompleteWordTape splitCompleteWordTape
  cases e : donorSlotEquiv.symm s with
  | inl b => exact congrArg r (e ▸ h)
  | inr z => obtain ⟨j,k⟩ := z; exact congrArg r (e ▸ h)

omit [MeasurableSingletonClass Bool] in
theorem splitCompleteWordTape_exact_law :
    (Measure.infinitePi (fun _ : CompleteWordSlot => fairDigit)).map splitCompleteWordTape =
      (Measure.infinitePi (fun _ : KeptWordSlot => fairDigit)).prod
        (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => fairDigit))) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => Bool)
    donorSlotEquiv.symm
  let J := MeasurableEquiv.sumPiEquivProdPi (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => Bool)
  let C := MeasurableEquiv.curry ℕ ℕ Bool
  have he : splitCompleteWordTape = Prod.map id C ∘ J ∘ E := by
    funext r
    apply Prod.ext
    · funext b
      change r (donorSlotEquiv (.inl b)) =
        Equiv.piCongrLeft (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => Bool)
          donorSlotEquiv.symm r (.inl b)
      simp [Equiv.piCongrLeft_apply_eq_cast]
    · funext j k
      change r (donorSlotEquiv (.inr (j,k))) =
        Equiv.piCongrLeft (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => Bool)
          donorSlotEquiv.symm r (.inr (j,k))
      simp [Equiv.piCongrLeft_apply_eq_cast]
  rw [he,← Measure.map_map (measurable_id.prodMap C.measurable) (J.measurable.comp E.measurable),
    ← Measure.map_map J.measurable E.measurable]
  have hE := Measure.infinitePi_map_piCongrLeft (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => fairDigit)
    donorSlotEquiv.symm
  change (Measure.infinitePi (fun _ : CompleteWordSlot => fairDigit)).map E =
    Measure.infinitePi (fun _ : KeptWordSlot ⊕ (ℕ × ℕ) => fairDigit) at hE
  have hC : (Measure.infinitePi (fun _ : ℕ × ℕ => fairDigit)).map C =
      Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => fairDigit)) :=
    Measure.infinitePi_map_curry (fun (_ _ : ℕ) => fairDigit)
  rw [hE,infinitePi_sum_split,← Measure.map_prod_map _ _ measurable_id C.measurable,
    Measure.map_id,hC]

noncomputable def newWordFromKept {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (p : (∀ i, ChainKey (C i)) × (KeptWordSlot → Bool)) (j : ℕ) : Fin (d j) → Bool :=
  wordSample (C j) (advanceKey (C j) (p.1 j))
    (p.2 (.inl (.inl (occurrenceRank (fun a i => isPairedKey (a i)) p.1 j))))

def spareTapeFromKept (p : KeptWordSlot → Bool) : ℕ → Bool :=
  fun k => p (.inl (.inr k))

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem scheduled_new_word_and_spare_exact {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) :
    let q := readCompletePhysicalDonors d C w
    let b := (splitCompleteWordTape q.2).1
    (newWordFromKept C (q.1,b),spareTapeFromKept b) = fairWordOutput d C w := by
  let a := fun i => readKey (C i) (w i)
  apply Prod.ext
  · funext j
    have hword (s : FairDonorSlot) :
        (readCompletePhysicalDonors d C w).2 (.inl s) =
          wordOrientation (C (physicalDonorAddress C a s)) (w (physicalDonorAddress C a s)) false :=
      rfl
    by_cases hj : isPairedKey (a j)
    · change wordSample (C j) (advanceKey (C j) (a j))
        ((readCompletePhysicalDonors d C w).2 (.inl (.inl (occurrenceRank
          (fun a i => isPairedKey (a i)) a j)))) =
        wordSample (C j) (advanceKey (C j) (a j))
          (wordOrientation (C (physicalDonorAddress C a (useSlot
            (fun a i => isPairedKey (a i)) a (j,false))))
            (w (physicalDonorAddress C a (useSlot (fun a i => isPairedKey (a i)) a (j,false)))) false)
      have hslot : useSlot (fun a i => isPairedKey (a i)) a (j,false) =
          .inl (occurrenceRank (fun a i => isPairedKey (a i)) a j) := by
        unfold useSlot
        rw [ite_eq_right (by decide : false ≠ true),ite_eq_left hj]
      rw [hword,hslot]
    · unfold newWordFromKept fairWordOutput
      change wordSample (C j) (advanceKey (C j) (a j)) _ =
        wordSample (C j) (advanceKey (C j) (a j)) _
      cases e : a j with
      | inl p =>
        rw [e] at hj
        exact (hj trivial).elim
      | inr p => rfl
  · rfl

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

abbrev FairBase {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i)) :=
  (∀ i, ChainKey (C i)) × (KeptWordSlot → Bool)

noncomputable def fairBaseLaw {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))] : Measure (FairBase C) :=
  (Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))).prod
    (Measure.infinitePi (fun _ : KeptWordSlot => fairDigit))

noncomputable def physicalWordSchedule {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (w : ∀ i, Fin (d i) → Bool) : FairBase C × (ℕ → ℕ → Bool) :=
  let r := readCompletePhysicalDonors d C w
  let p := splitCompleteWordTape r.2
  ((r.1,p.1),p.2)

theorem physicalWordSchedule_measurable {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (physicalWordSchedule C) := by
  let A := ∀ i, ChainKey (C i)
  let Q := KeptWordSlot → Bool
  let D := ℕ → ℕ → Bool
  let φ : A × (Q × D) ≃ᵐ (A × Q) × D := MeasurableEquiv.prodAssoc.symm
  exact φ.measurable.comp ((measurable_id.prodMap splitCompleteWordTape_measurable).comp
    (measurable_readCompletePhysicalDonors d C))

theorem physicalWordSchedule_law {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (h : ∀ᵐ a ∂(Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))),
      ∀ n, ∃ j, n ≤ j ∧ isPairedKey (a j)) :
    (Measure.infinitePi (fun i => fairWords (d i))).map (physicalWordSchedule C) =
      (fairBaseLaw C).prod
        (Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => fairDigit))) := by
  let A := ∀ i, ChainKey (C i)
  let Q := KeptWordSlot → Bool
  let D := ℕ → ℕ → Bool
  let φ : A × (Q × D) ≃ᵐ (A × Q) × D := MeasurableEquiv.prodAssoc.symm
  let a := Measure.infinitePi (fun i => (fairWords (d i)).map (readKey (C i)))
  let b := Measure.infinitePi (fun _ : KeptWordSlot => fairDigit)
  let c := Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : ℕ => fairDigit))
  change (Measure.infinitePi (fun i => fairWords (d i))).map
    (φ ∘ Prod.map id splitCompleteWordTape ∘ readCompletePhysicalDonors d C) = _
  rw [← Measure.map_map φ.measurable
    ((measurable_id.prodMap splitCompleteWordTape_measurable).comp
      (measurable_readCompletePhysicalDonors d C)),
    ← Measure.map_map (measurable_id.prodMap splitCompleteWordTape_measurable)
      (measurable_readCompletePhysicalDonors d C),read_complete_physical_donors_law d C h,
    ← Measure.map_prod_map _ _ measurable_id splitCompleteWordTape_measurable,
    Measure.map_id,splitCompleteWordTape_exact_law]
  have ht : ((a.prod b).prod c).map φ.symm = a.prod (b.prod c) := Measure.prodAssoc_prod
  change (a.prod (b.prod c)).map φ = (a.prod b).prod c
  rw [← ht,Measure.map_map φ.measurable φ.symm.measurable]
  exact Measure.map_id

noncomputable def oldWordFromBaseDonors {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (p : FairBase C × (ℕ → ℕ → Bool)) : (j : ℕ) → Fin (d j) → Bool :=
  rebuildOldWord C (p.1.1, joinCompleteWordTape (p.1.2,p.2))

theorem oldWordFromBaseDonors_measurable {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (oldWordFromBaseDonors C) :=
  (measurable_rebuildOldWord d C).comp (measurable_fst.fst.prodMk
    (joinCompleteWordTape_measurable.comp (measurable_fst.snd.prodMk measurable_snd)))

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem oldWordFromBaseDonors_actual {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (w : (i : ℕ) → Fin (d i) → Bool) :
    oldWordFromBaseDonors C (physicalWordSchedule C w) = w := by
  change rebuildOldWord C ((readCompletePhysicalDonors d C w).1,
    joinCompleteWordTape (splitCompleteWordTape (readCompletePhysicalDonors d C w).2)) = _
  rw [joinCompleteWordTape_split]
  exact rebuild_all_original_words C w

omit [MeasurableSpace Bool] [MeasurableSingletonClass Bool] in
theorem oldWordFromBaseDonors_causal {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    (a : FairBase C) (j : ℕ) (v v' : ℕ → ℕ → Bool) (h : ∀ i < j, v i = v' i) :
    oldWordFromBaseDonors C (a,v) j = oldWordFromBaseDonors C (a,v') j := by
  apply old_word_reads_only_earlier_donors
  intro s hs
  rcases s with (i|⟨i,k⟩|i)|i
  · rfl
  · exact congrFun (h i hs) k
  · rfl
  · rfl

theorem newWordFromKept_measurable {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))] :
    Measurable (newWordFromKept C) := by
  let A := ∀ i, ChainKey (C i)
  let p (a : A) (j : ℕ) := isPairedKey (a j)
  have hp (j : ℕ) : MeasurableSet {a | p a j} := by
    have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
    exact ({x : ChainKey (C j) | isPairedKey x}.to_countable.measurableSet).preimage
      (measurable_pi_apply j)
  apply Measurable.of_eval
  intro j
  let read (r : (KeptWordSlot → Bool) × ℕ) := r.1 (.inl (.inl r.2))
  have hRead : Measurable read := by
    apply measurable_from_prod_countable_left
    intro s
    change Measurable (fun x : KeptWordSlot → Bool => x (.inl (.inl s)))
    exact measurable_pi_apply _
  have hBit := hRead.comp (measurable_snd.prodMk
    ((measurable_occurrenceRank p hp j).comp measurable_fst))
  have : Countable (ChainKey (C j)) := (readKey_surjective (C j)).countable
  have hWord : Measurable (fun z : ChainKey (C j) × Bool =>
      wordSample (C j) (advanceKey (C j) z.1) z.2) := measurable_of_countable _
  exact hWord.comp (((measurable_pi_apply j).comp measurable_fst).prodMk hBit)

omit [MeasurableSingletonClass Bool] in
theorem spareTapeFromKept_measurable : Measurable spareTapeFromKept :=
  Measurable.of_eval fun k : ℕ =>
    measurable_pi_apply (X := fun _ : KeptWordSlot => Bool) (.inl (.inr k))

theorem new_and_spare_on_fairBaseLaw {d : ℕ → ℕ} (C : (i : ℕ) → BooleanChains (d i))
    [∀ i, MeasurableSpace (ChainKey (C i))]
    [∀ i, MeasurableSingletonClass (ChainKey (C i))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞) :
    (fairBaseLaw C).map (fun a => (newWordFromKept C a, spareTapeFromKept a.2)) =
      (Measure.infinitePi (fun i => fairWords (d i))).prod
        (Measure.infinitePi (fun _ : ℕ => fairDigit)) := by
  let μ := Measure.infinitePi (fun i => fairWords (d i))
  let B := Measure.infinitePi (fun _ : ℕ => fairDigit)
  let D := Measure.infinitePi (fun _ : ℕ => B)
  let F (a : FairBase C) := (newWordFromKept C a, spareTapeFromKept a.2)
  have hF : Measurable F := (newWordFromKept_measurable C).prodMk
    (spareTapeFromKept_measurable.comp measurable_snd)
  have hSchedule : μ.map (physicalWordSchedule C) = (fairBaseLaw C).prod D :=
    physicalWordSchedule_law C (almost_all_paired_keys d C hs)
  have hFst : ((fairBaseLaw C).prod D).map Prod.fst = fairBaseLaw C := measurePreserving_fst.map_eq
  change (fairBaseLaw C).map F = μ.prod B
  rw [← hFst,← hSchedule,Measure.map_map measurable_fst (physicalWordSchedule_measurable C),
    Measure.map_map hF (measurable_fst.comp (physicalWordSchedule_measurable C))]
  have ht : F ∘ Prod.fst ∘ physicalWordSchedule C = fairWordOutput d C :=
    funext (scheduled_new_word_and_spare_exact C)
  rw [ht]
  exact (fair_word_forward_pair d C hs).2.1

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem joint_coupling_word_transition {I X Y : Type*} [MeasurableSpace I]
    [Countable I] [MeasurableSingletonClass I] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : I → Measure X) (Q : I → Measure (X × Y)) [∀ i, IsFiniteMeasure (Q i)]
    (hP : ∀ i, (Q i).map Prod.fst = P i) :
    ∃ R : I × (X × ℝ) → Y, Measurable R ∧
      ∀ i, ((P i).prod ConditionalRead.uniformReal).map
        (fun z => (z.1,R (i,z))) = Q i := by
  have h (i : I) : ∃ H : X × ℝ → Y, Measurable H ∧
      ((P i).prod ConditionalRead.uniformReal).map (fun z => (z.1,H z)) = Q i := by
    obtain ⟨T,hT,hQ⟩ := ConditionalRead.exists_standardBorel_replay (Q i)
    change (((Q i).map Prod.fst).prod ConditionalRead.uniformReal).map
      (fun z => (z.1,T z)) = Q i at hQ
    rw [hP i] at hQ
    exact ⟨T,hT,hQ⟩
  choose T hT hQ using h
  refine ⟨fun z => T z.1 z.2,measurable_from_prod_countable_right hT,hQ⟩

theorem joint_word_law_sampler {I X : Type*} [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (P : I → Measure X) [∀ i, IsProbabilityMeasure (P i)] :
    ∃ T : I × ℝ → X, Measurable T ∧
      ∀ i, ConditionalRead.uniformReal.map (fun u => T (i,u)) = P i := by
  have h (i : I) := ConditionalRead.exists_uniform_sample (P i)
  choose T hT hP using h
  exact ⟨fun z => T z.1 z.2,measurable_from_prod_countable_right hT,hP⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1400000 in

theorem fair_conditioned_physical_forward_pair {X : ℕ → Type*} [∀ j, MeasurableSpace (X j)]
    [∀ j, StandardBorelSpace (X j)] [∀ j, Nonempty (X j)]
    (d : ℕ → ℕ) (C : (j : ℕ) → BooleanChains (d j))
    [∀ j, MeasurableSpace (ChainKey (C j))] [∀ j, MeasurableSingletonClass (ChainKey (C j))]
    (hs : (∑' i, ((3 * (d i).choose (d i/2) : Nat) : ℝ≥0∞) /
      ((2^(d i) : Nat) : ℝ≥0∞)) ≠ ∞)
    (P : (j : ℕ) → (Fin (d j) → Bool) → Measure (X j))
    [∀ j b, IsProbabilityMeasure (P j b)]
    (read : (j : ℕ) → X j → (Fin (d j) → Bool)) (hr : ∀ j, Measurable (read j))
    (hRead : ∀ j b, ∀ᵐ x ∂P j b, read j x = b)
    (Q : (j : ℕ) → (Fin (d j) → Bool) → (Fin (d j) → Bool) → Measure (X j × X j))
    [∀ j b c, IsFiniteMeasure (Q j b c)]
    (hQ₁ : ∀ j b c, (Q j b c).map Prod.fst = P j b)
    (hQ₂ : ∀ j b c, (Q j b c).map Prod.snd = P j c)
    (R : (j : ℕ) → Set (X j × X j)) (hR : ∀ j, MeasurableSet (R j))
    (hQOrd : ∀ j b c, (∀ k, bitRank (b k) ≤ bitRank (c k)) → ∀ᵐ p ∂Q j b c, p ∈ R j) :
    let μ := Measure.infinitePi (fun j => (fairWords (d j)).bind (P j))
    ∃ (S : (∀ j, X j) → (∀ j, X j)) (U : (∀ j, X j) → ℝ),
      Measurable S ∧ Measurable U ∧
      μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂μ, ∀ᶠ j in atTop, (x j,S x j) ∈ R j) := by
  let K := FairBase C
  let B (j : ℕ) := Fin (d j) → Bool
  let V := ℕ → Bool
  let κ := fairBaseLaw C
  let δ := Measure.infinitePi (fun _ : ℕ => fairDigit)
  let m := ConditionalRead.uniformReal
  let μ := Measure.infinitePi (fun j => (fairWords (d j)).bind (P j))
  have hκ : IsProbabilityMeasure κ := by
    unfold κ fairBaseLaw
    have hp (j : ℕ) : IsProbabilityMeasure ((fairWords (d j)).map (readKey (C j))) :=
      ⟨by rw [Measure.map_apply (measurable_of_countable (readKey (C j)))
        MeasurableSet.univ,preimage_univ,measure_univ]⟩
    infer_instance
  have hδ : NullSingletonClass δ := fair_bernoulli_null_singletons
  obtain ⟨real,hReal,hRealLaw⟩ := ConditionalRead.exists_uniform_read δ
  have hSample (j : ℕ) : ∃ W : B j × ℝ → X j, Measurable W ∧
      ∀ b, m.map (fun u => W (b,u)) = P j b :=
    joint_word_law_sampler (P j)
  choose W hW hWLaw using hSample
  have hTrans (j : ℕ) : ∃ F : (B j × B j) × (X j × ℝ) → X j, Measurable F ∧
      ∀ b c, ((P j b).prod m).map (fun z => (z.1,F ((b,c),z))) = Q j b c := by
    obtain ⟨F,hF,hFQ⟩ := joint_coupling_word_transition
      (fun a : B j × B j => P j a.1) (fun a => Q j a.1 a.2) (fun a => hQ₁ j a.1 a.2)
    exact ⟨F,hF,fun b c => hFQ (b,c)⟩
  choose T₀ hT₀ hT₀Law using hTrans
  let T (j : ℕ) (v : (B j × B j) × (X j × V)) :=
    T₀ j (v.1,(v.2.1,real v.2.2))
  have hT (j : ℕ) : Measurable (T j) :=
    (hT₀ j).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (hReal.comp measurable_snd.snd)))
  have hTQ (j : ℕ) (b c : B j) : ((P j b).prod δ).map
      (fun z => (z.1,T j ((b,c),z))) = Q j b c := by
    have hBase : Measurable (fun z : X j × ℝ => (z.1,T₀ j ((b,c),z))) :=
      measurable_fst.prodMk ((hT₀ j).comp measurable_prodMk_left)
    change ((P j b).prod δ).map
      ((fun z : X j × ℝ => (z.1,T₀ j ((b,c),z))) ∘ Prod.map id real) = _
    rw [← Measure.map_map hBase (measurable_id.prodMap hReal),
      ← Measure.map_prod_map _ _ measurable_id hReal,Measure.map_id,hRealLaw,hT₀Law]
  have hTLaw (j : ℕ) (b c : B j) : ((P j b).prod δ).map
      (fun z => T j ((b,c),z)) = P j c := by
    have hBase : Measurable (fun z : X j × V => (z.1,T j ((b,c),z))) :=
      measurable_fst.prodMk ((hT j).comp measurable_prodMk_left)
    have he := congrArg (fun ξ : Measure (X j × X j) => ξ.map Prod.snd) (hTQ j b c)
    change ((((P j b).prod δ).map (fun z => (z.1,T j ((b,c),z)))).map Prod.snd) =
      (Q j b c).map Prod.snd at he
    rw [Measure.map_map measurable_snd hBase,hQ₂] at he
    exact he
  let f := physicalWordSchedule C
  let old := oldWordFromBaseDonors C
  let new := newWordFromKept C
  let spare (p : K) := spareTapeFromKept p.2
  have hF : Measurable f := physicalWordSchedule_measurable C
  have hOld : Measurable old := oldWordFromBaseDonors_measurable C
  have hNew : Measurable new := newWordFromKept_measurable C
  have hSpare : Measurable spare := spareTapeFromKept_measurable.comp measurable_snd
  have hFLaw : (Measure.infinitePi (fun i => fairWords (d i))).map f =
      κ.prod (Measure.infinitePi (fun _ : ℕ => δ)) :=
    physicalWordSchedule_law C (almost_all_paired_keys d C hs)
  have hNewLaw : κ.map (fun a => (new a,spare a)) =
      (Measure.infinitePi (fun i => fairWords (d i))).prod δ := new_and_spare_on_fairBaseLaw C hs
  let F (x : ∀ j, X j) :=
    let w := fun j => read j (x j)
    let z := f w
    ((fun j => T j ((w j,new z.1 j),(x j,z.2 j))),spare z.1)
  have hPair : Measurable F ∧ μ.map F = μ.prod δ :=
    physical_pair_from_causal_label_schedule κ δ (fun j => fairWords (d j)) (fun _ => δ)
      P hF hFLaw hOld hNew hSpare (oldWordFromBaseDonors_actual C) (oldWordFromBaseDonors_causal C)
      hNewLaw read hr hRead W hW hWLaw T hT hTLaw
  let L (j : ℕ) := {z : B j × B j | ∀ k, bitRank (z.1 k) ≤ bitRank (z.2 k)}
  have hL (j : ℕ) : MeasurableSet (L j) := (L j).to_countable.measurableSet
  have hTOrd (j : ℕ) (b c : B j) (h : (b,c) ∈ L j) : ∀ᵐ z ∂(P j b).prod δ,
      (z.1,T j ((b,c),z)) ∈ R j := by
    refine ae_of_ae_map (p := fun z => z ∈ R j)
      (measurable_fst.prodMk ((hT j).comp measurable_prodMk_left)).aemeasurable ?_
    change ∀ᵐ z ∂(((P j b).prod δ).map (fun z => (z.1,T j ((b,c),z)))), z ∈ R j
    rw [hTQ j b c]
    exact hQOrd j b c h
  have hLabelOrd : ∀ᵐ b ∂Measure.infinitePi (fun i => fairWords (d i)),
      ∀ᶠ j in atTop, (b j,new (f b).1 j) ∈ L j := by
    filter_upwards [(fair_word_forward_pair d C hs).2.2] with b hb
    have he : new (f b).1 = (fairWordOutput d C b).1 :=
      congrArg Prod.fst (scheduled_new_word_and_spare_exact C b)
    rwa [he]
  have hOrd : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, (x j,(F x).1 j) ∈ R j :=
    physical_pair_has_eventual_relation κ (fun j => fairWords (d j)) (fun _ => δ)
      P hF hFLaw hOld hNew (oldWordFromBaseDonors_actual C) (oldWordFromBaseDonors_causal C)
      read hr hRead W hW hWLaw T hT L hL R hR hTOrd hLabelOrd
  refine ⟨fun x => (F x).1,fun x => real (F x).2,hPair.1.fst,hReal.comp hPair.1.snd,?_,hOrd⟩
  change μ.map (Prod.map id real ∘ F) = _
  rw [← Measure.map_map (measurable_id.prodMap hReal) hPair.1,hPair.2,
    ← Measure.map_prod_map _ _ measurable_id hReal,Measure.map_id,hRealLaw]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

theorem combine_ordered_child_transitions {I : Type*} [Finite I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    (L : (i : I) → Bool → Bool → Measure (X i × X i))
    [∀ i a b, IsProbabilityMeasure (L i a b)]
    (hFst : ∀ i a b, (L i a b).map Prod.fst = P i a)
    (hSnd : ∀ i a b, (L i a b).map Prod.snd = P i b)
    (R : (i : I) → Set (X i × X i)) (hR : ∀ i, MeasurableSet (R i))
    (hUp : ∀ i a b, a ≤ b → ∀ᵐ p ∂(L i a b), p ∈ R i)
    (ζ : Measure ((I → Bool) × (I → Bool))) [IsProbabilityMeasure ζ]
    (hζ : ∀ᵐ p ∂ζ, ∀ i, p.1 i ≤ p.2 i) :
    ∃ Q : Measure (∀ i, X i × X i),
      Q.map (fun p i => (p i).1) =
        (ζ.map Prod.fst).bind (fun a => Measure.infinitePi (fun i => P i (a i))) ∧
      Q.map (fun p i => (p i).2) =
        (ζ.map Prod.snd).bind (fun b => Measure.infinitePi (fun i => P i (b i))) ∧
      (∀ᵐ p ∂Q, ∀ i, p i ∈ R i) := by
  let K (a : (I → Bool) × (I → Bool)) := Measure.infinitePi (fun i => L i (a.1 i) (a.2 i))
  let H (a : I → Bool) := Measure.infinitePi (fun i => P i (a i))
  let f (w : ∀ i, X i × X i) (i : I) := (w i).1
  let g (w : ∀ i, X i × X i) (i : I) := (w i).2
  have hK : Measurable K := measurable_of_countable _
  have hH : Measurable H := measurable_of_countable _
  have hf : Measurable f := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hfl (a : (I → Bool) × (I → Bool)) : (K a).map f = H a.1 := by
    change (Measure.infinitePi (fun i => L i (a.1 i) (a.2 i))).map (fun w i => (w i).1) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst)]
    exact congrArg Measure.infinitePi (funext fun i => hFst i (a.1 i) (a.2 i))
  have hgl (a : (I → Bool) × (I → Bool)) : (K a).map g = H a.2 := by
    change (Measure.infinitePi (fun i => L i (a.1 i) (a.2 i))).map (fun w i => (w i).2) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    exact congrArg Measure.infinitePi (funext fun i => hSnd i (a.1 i) (a.2 i))
  refine ⟨ζ.bind K,?_,?_,?_⟩
  · change (ζ.bind K).map f = (ζ.map Prod.fst).bind H
    rw [Measure.map_bind hK.aemeasurable hf.aemeasurable,
      Measure.bind_map measurable_fst.aemeasurable hH.aemeasurable]
    exact congrArg (Measure.bind ζ) (funext hfl)
  · change (ζ.bind K).map g = (ζ.map Prod.snd).bind H
    rw [Measure.map_bind hK.aemeasurable hg.aemeasurable,
      Measure.bind_map measurable_snd.aemeasurable hH.aemeasurable]
    exact congrArg (Measure.bind ζ) (funext hgl)
  · let bad := {p : ∀ i, X i × X i | ¬∀ i, p i ∈ R i}
    have hbEq : bad = (⋂ i, (fun p : ∀ j, X j × X j => p i) ⁻¹' R i)ᶜ := by
      ext x
      simp [bad]
    have hbad : MeasurableSet bad := hbEq ▸ (MeasurableSet.iInter
      (fun i => (measurable_pi_apply i) (hR i))).compl
    change (ζ.bind K) bad = 0
    rw [Measure.bind_apply hbad hK.aemeasurable]
    have heq : (fun a => K a bad) =ᵐ[ζ] fun _ => 0 := by
      filter_upwards [hζ] with a ha
      have hEach (i : I) : ∀ᵐ p ∂K a, p i ∈ R i := by
        refine ae_of_ae_map (μ := K a) (p := fun p => p ∈ R i)
          (measurable_pi_apply i).aemeasurable ?_
        change ∀ᵐ p ∂(Measure.infinitePi (fun i => L i (a.1 i) (a.2 i))).map
          (fun w => w i), p ∈ R i
        rw [Measure.infinitePi_map_eval]
        exact hUp i _ _ (ha i)
      exact ae_iff.1 (ae_all_iff.2 hEach)
    rw [lintegral_congr_ae heq,lintegral_zero]

theorem combine_extreme_word_conditional_laws {I : Type*} [Finite I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    (L : (i : I) → Bool → Bool → Measure (X i × X i))
    [∀ i a b, IsProbabilityMeasure (L i a b)]
    (hFst : ∀ i a b, (L i a b).map Prod.fst = P i a)
    (hSnd : ∀ i a b, (L i a b).map Prod.snd = P i b)
    (R : (i : I) → Set (X i × X i)) (hR : ∀ i, MeasurableSet (R i))
    (hUp : ∀ i a b, a ≤ b → ∀ᵐ p ∂(L i a b), p ∈ R i)
    (s t : Measure (I → Bool)) [IsProbabilityMeasure s] [IsProbabilityMeasure t]
    (hExt : (∀ᵐ a ∂s, a = fun _ => false) ∨ (∀ᵐ b ∂t, b = fun _ => true)) :
    ∃ Q : Measure (∀ i, X i × X i),
      Q.map (fun p i => (p i).1) = s.bind (fun a => Measure.infinitePi (fun i => P i (a i))) ∧
      Q.map (fun p i => (p i).2) = t.bind (fun b => Measure.infinitePi (fun i => P i (b i))) ∧
      (∀ᵐ p ∂Q, ∀ i, p i ∈ R i) := by
  have h : ∀ᵐ z ∂(s.prod t), ∀ i, z.1 i ≤ z.2 i := by
    rcases hExt with ha|hb
    · have hfa : ∀ᵐ z ∂(s.prod t), z.1 = fun _ => false := by
        refine ae_of_ae_map (μ := s.prod t) (p := fun a => a = fun _ => false)
          measurable_fst.aemeasurable ?_
        rwa [measurePreserving_fst.map_eq]
      filter_upwards [hfa] with z hz
      intro i
      rw [hz]
      exact Bool.false_le _
    · have hfb : ∀ᵐ z ∂(s.prod t), z.2 = fun _ => true := by
        refine ae_of_ae_map (μ := s.prod t) (p := fun b => b = fun _ => true)
          measurable_snd.aemeasurable ?_
        rwa [measurePreserving_snd.map_eq]
      filter_upwards [hfb] with z hz
      intro i
      rw [hz]
      exact Bool.le_true _
  obtain ⟨Q,hQ₁,hQ₂,hQ⟩ := combine_ordered_child_transitions P L hFst hSnd R hR hUp (s.prod t) h
  rw [measurePreserving_fst.map_eq] at hQ₁
  rw [measurePreserving_snd.map_eq] at hQ₂
  exact ⟨Q,hQ₁,hQ₂,hQ⟩

theorem mixture_read_label {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) {H : A → Measure B} (hH : Measurable H)
    {read : B → A} (hr : Measurable read) (hCal : ∀ a, (H a).map read = Measure.dirac a) :
    (σ.bind H).map read = σ := by
  rw [Measure.map_bind hH.aemeasurable hr.aemeasurable]
  simp only [hCal,Measure.bind_dirac]

theorem mixture_restrict_label {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) {H : A → Measure B} (hH : Measurable H)
    {read : B → A} (hr : Measurable read) (hCal : ∀ a, (H a).map read = Measure.dirac a)
    {S : Set A} (hS : MeasurableSet S) :
    (σ.bind H).restrict (read ⁻¹' S) = (σ.restrict S).bind H := by
  ext T hT
  rw [Measure.restrict_apply hT,Measure.bind_apply (hT.inter (hr hS)) hH.aemeasurable,
    Measure.bind_apply hT hH.aemeasurable,← lintegral_indicator hS]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    have hz : H a (read ⁻¹' S)ᶜ = 0 := by
      rw [← preimage_compl,← Measure.map_apply hr hS.compl,hCal,Measure.dirac_apply' _ hS.compl]
      simp [ha]
    exact measure_inter_conull hz
  · rw [Set.indicator_of_notMem ha]
    have hz : H a (read ⁻¹' S) = 0 := by
      rw [← Measure.map_apply hr hS,hCal,Measure.dirac_apply' _ hS]
      simp [ha]
    exact measure_inter_null_of_null_right _ hz

theorem mixture_condition_label {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (σ : Measure A) {H : A → Measure B} (hH : Measurable H)
    {read : B → A} (hr : Measurable read) (hCal : ∀ a, (H a).map read = Measure.dirac a)
    {S : Set A} (hS : MeasurableSet S) :
    (σ.bind H)[| read ⁻¹' S] = (σ[| S]).bind H := by
  have e : (σ.bind H) (read ⁻¹' S) = σ S := by
    rw [← Measure.map_apply hr hS,mixture_read_label σ hH hr hCal]
  simp only [ProbabilityTheory.cond,mixture_restrict_label σ hH hr hCal hS,e,
    Measure.bind_smul _ _ hH.aemeasurable]

theorem conditional_word_group {I : Type*} [Finite I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    (r : (i : I) → X i → Bool) (hr : ∀ i, Measurable (r i))
    (hCal : ∀ i b, (P i b).map (r i) = Measure.dirac b)
    (σ : Measure (I → Bool)) {S : Set (I → Bool)} (hS : MeasurableSet S) :
    let H (a : I → Bool) := Measure.infinitePi (fun i => P i (a i))
    let read (w : ∀ i, X i) := fun i => r i (w i)
    (σ.bind H).map read = σ ∧ (σ.bind H)[| read ⁻¹' S] = (σ[| S]).bind H := by
  dsimp only
  let H (a : I → Bool) := Measure.infinitePi (fun i => P i (a i))
  let read (w : ∀ i, X i) := fun i => r i (w i)
  have hH : Measurable H := measurable_of_countable _
  have hread : Measurable read := Measurable.of_eval fun i => (hr i).comp (measurable_pi_apply i)
  have h : ∀ a, (H a).map read = Measure.dirac a := by
    intro a
    change (Measure.infinitePi (fun i => P i (a i))).map (fun w i => r i (w i)) = _
    rw [Measure.infinitePi_map_pi _ hr,← Measure.infinitePi_dirac a]
    exact congrArg Measure.infinitePi (funext fun i => hCal i (a i))
  exact ⟨mixture_read_label σ hH hread h,mixture_condition_label σ hH hread h hS⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

theorem finite_independent_word_mixture {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (D : I → Measure Bool) [∀ i, IsProbabilityMeasure (D i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)] :
    (Measure.infinitePi D).bind (fun a => Measure.infinitePi (fun i => P i (a i))) =
      Measure.infinitePi (fun i => (D i).bind (P i)) := by
  let μ := fun i => (D i).bind (P i)
  have hμ (i : I) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_bind
    (measurable_of_countable (P i)).aemeasurable (ae_of_all _ fun _ => inferInstance)
  change (Measure.infinitePi D).bind (fun a => Measure.infinitePi (fun i => P i (a i))) =
    Measure.infinitePi μ
  rw [Measure.infinitePi_eq_pi μ]
  symm
  apply Measure.pi_eq
  intro S hS
  have hH : Measurable (fun a : I → Bool => Measure.infinitePi (fun i => P i (a i))) :=
    measurable_of_countable _
  rw [Measure.bind_apply (MeasurableSet.pi Set.countable_univ (fun i _ => hS i)) hH.aemeasurable,
    lintegral_fintype,Measure.infinitePi_eq_pi D]
  simp only [Measure.pi_singleton]
  have e (a : I → Bool) :
      Measure.infinitePi (fun i => P i (a i)) (Set.univ.pi S) = ∏ i, P i (a i) (S i) := by
    rw [Measure.infinitePi_eq_pi,Measure.pi_pi]
  simp only [e,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => P i b (S i) * D i {b})]
  congrm ∏ i, ?_
  unfold μ
  rw [Measure.bind_apply (hS i) (measurable_of_countable (P i)).aemeasurable,lintegral_fintype]

theorem finite_product_conditioned_on_read {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (D : I → Measure Bool) [∀ i, IsProbabilityMeasure (D i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    (r : (i : I) → X i → Bool) (hr : ∀ i, Measurable (r i))
    (hCal : ∀ i b, (P i b).map (r i) = Measure.dirac b)
    {S : Set (I → Bool)} (hS : MeasurableSet S) :
    let M := Measure.infinitePi (fun i => (D i).bind (P i))
    let read (w : ∀ i, X i) := fun i => r i (w i)
    M.map read = Measure.infinitePi D ∧
      M[| read ⁻¹' S] = ((Measure.infinitePi D)[| S]).bind
        (fun a => Measure.infinitePi (fun i => P i (a i))) := by
  dsimp only
  rw [← finite_independent_word_mixture D P]
  exact conditional_word_group P r hr hCal (Measure.infinitePi D) hS

theorem finite_product_extreme_reading_usable {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (D : I → Measure Bool) [∀ i, IsProbabilityMeasure (D i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    (L : (i : I) → Bool → Bool → Measure (X i × X i))
    [∀ i a b, IsProbabilityMeasure (L i a b)]
    (hFst : ∀ i a b, (L i a b).map Prod.fst = P i a)
    (hSnd : ∀ i a b, (L i a b).map Prod.snd = P i b)
    (R : (i : I) → Set (X i × X i)) (hR : ∀ i, MeasurableSet (R i))
    (hUp : ∀ i a b, a ≤ b → ∀ᵐ p ∂(L i a b), p ∈ R i)
    (r : (i : I) → X i → Bool) (hr : ∀ i, Measurable (r i))
    (hCal : ∀ i b, (P i b).map (r i) = Measure.dirac b)
    (S : Set (I → Bool))
    (hExt : S = {fun _ => false} ∨ Sᶜ = {fun _ => true})
    (hLow : (Measure.infinitePi D) S ≠ 0)
    (hHigh : (Measure.infinitePi D) Sᶜ ≠ 0) :
    let M := Measure.infinitePi (fun i => (D i).bind (P i))
    let read (w : ∀ i, X i) := fun i => r i (w i)
    ∃ Q : Measure (∀ i, X i × X i),
      Q.map (fun p i => (p i).1) = M[| read ⁻¹' S] ∧
      Q.map (fun p i => (p i).2) = M[| read ⁻¹' Sᶜ] ∧
      (∀ᵐ p ∂Q, ∀ i, p i ∈ R i) := by
  let σ := Measure.infinitePi D
  have hS : MeasurableSet S := S.to_countable.measurableSet
  have hσ₀ : IsProbabilityMeasure σ[| S] := cond_isProbabilityMeasure hLow
  have hσ₁ : IsProbabilityMeasure σ[| Sᶜ] := cond_isProbabilityMeasure hHigh
  have hP : (∀ᵐ a ∂σ[|S], a = fun _ => false) ∨ (∀ᵐ b ∂σ[|Sᶜ], b = fun _ => true) := by
    rcases hExt with h|h
    · left
      rw [h]
      exact ae_cond_mem (measurableSet_singleton _)
    · right
      rw [h]
      exact ae_cond_mem (measurableSet_singleton _)
  obtain ⟨Q,hQ₁,hQ₂,hQ⟩ :=
    combine_extreme_word_conditional_laws P L hFst hSnd R hR hUp σ[|S] σ[|Sᶜ] hP
  exact ⟨Q,hQ₁.trans (finite_product_conditioned_on_read D P r hr hCal hS).2.symm,
    hQ₂.trans (finite_product_conditioned_on_read D P r hr hCal hS.compl).2.symm,hQ⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

structure OrderedBinaryReading {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (R : Set (X × X)) where
  lower : Set X
  measurable_lower : MeasurableSet lower
  lower_positive : μ lower ≠ 0
  upper_positive : μ lowerᶜ ≠ 0
  transport : Measure (X × X)
  transport_fst : transport.map Prod.fst = μ[|lower]
  transport_snd : transport.map Prod.snd = μ[|lowerᶜ]
  transport_ordered : ∀ᵐ z ∂transport, z ∈ R

namespace OrderedBinaryReading

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : Set (X × X)}

noncomputable def read (P : OrderedBinaryReading μ R) (x : X) : Bool :=
  decide (x ∉ P.lower)

theorem read_measurable (P : OrderedBinaryReading μ R) : Measurable P.read := by
  unfold read
  classical
  have he : (fun x : X => decide (x ∉ P.lower)) =
      fun x => if x ∈ P.lower then false else true := by
    funext x; by_cases hx : x ∈ P.lower <;> simp [hx]
  rw [he]
  exact measurable_const.ite P.measurable_lower measurable_const

theorem read_false (P : OrderedBinaryReading μ R) : P.read ⁻¹' {false} = P.lower := by
  ext x
  simp [read]

theorem read_true (P : OrderedBinaryReading μ R) : P.read ⁻¹' {true} = P.lowerᶜ := by
  ext x
  simp [read]

noncomputable def digits (P : OrderedBinaryReading μ R) : Measure Bool :=
  μ.map P.read

noncomputable def law (P : OrderedBinaryReading μ R) (b : Bool) : Measure X :=
  μ[|P.read ⁻¹' {b}]

theorem digits_probability [IsProbabilityMeasure μ] (P : OrderedBinaryReading μ R) :
    IsProbabilityMeasure P.digits :=
  ⟨by rw [digits,Measure.map_apply P.read_measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

theorem law_probability [IsFiniteMeasure μ] (P : OrderedBinaryReading μ R) (b : Bool) :
    IsProbabilityMeasure (P.law b) := by
  apply cond_isProbabilityMeasure
  cases b
  · rw [P.read_false]; exact P.lower_positive
  · rw [P.read_true]; exact P.upper_positive

theorem law_calibrated [IsFiniteMeasure μ] (P : OrderedBinaryReading μ R) (b : Bool) :
    (P.law b).map P.read = Measure.dirac b := by
  have hP := P.law_probability b
  have h : ∀ᵐ x ∂P.law b, P.read x = b :=
    ae_cond_mem (P.read_measurable (measurableSet_singleton b))
  have he : P.read =ᵐ[P.law b] (fun _ => b) := h
  rw [Measure.map_congr he,Measure.map_const,measure_univ,one_smul]

theorem law_mixture [IsFiniteMeasure μ] (P : OrderedBinaryReading μ R) :
    P.digits.bind P.law = μ := by
  ext S hS
  rw [Measure.bind_apply hS (measurable_of_countable P.law).aemeasurable,lintegral_fintype]
  have he := congrArg (fun m : Measure X => m S) (sum_meas_smul_cond_fiber P.read_measurable μ)
  rw [Measure.finsetSum_apply] at he
  simp only [Measure.smul_apply,smul_eq_mul] at he
  simp_rw [digits,Measure.map_apply P.read_measurable (measurableSet_singleton _)]
  simpa only [law,mul_comm] using he

theorem digits_false (P : OrderedBinaryReading μ R) : P.digits {false} = μ P.lower := by
  rw [digits,Measure.map_apply P.read_measurable (measurableSet_singleton false),P.read_false]

theorem digits_true (P : OrderedBinaryReading μ R) : P.digits {true} = μ P.lowerᶜ := by
  rw [digits,Measure.map_apply P.read_measurable (measurableSet_singleton true),P.read_true]

noncomputable def transitions (P : OrderedBinaryReading μ R) (b c : Bool) :
    Measure (X × X) :=
  if b = c then (P.law b).map (fun x => (x,x))
  else if b then (P.law b).prod (P.law c)
  else P.transport

theorem transition_correct [IsFiniteMeasure μ] (P : OrderedBinaryReading μ R)
    (hR : MeasurableSet R) (hRef : ∀ x, (x,x) ∈ R) (b c : Bool) :
    (P.transitions b c).map Prod.fst = P.law b ∧
      (P.transitions b c).map Prod.snd = P.law c ∧
      (b ≤ c → ∀ᵐ z ∂P.transitions b c, z ∈ R) := by
  have hm (b : Bool) := P.law_probability b
  have hD : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
  by_cases he : b = c
  · subst c
    unfold transitions
    rw [ite_eq_left (show b = b from rfl)]
    rw [Measure.map_map measurable_fst hD,Measure.map_map measurable_snd hD]
    refine ⟨Measure.map_id,Measure.map_id,fun _ => ?_⟩
    exact (ae_map_iff hD.aemeasurable (p := fun z => z ∈ R)
      hR).2 (ae_of_all _ hRef)
  · cases b <;> cases c
    · contradiction
    · unfold transitions
      have he' : ¬false = true := by decide
      rw [ite_eq_right he']
      change P.transport.map Prod.fst = P.law false ∧
        P.transport.map Prod.snd = P.law true ∧
        (false ≤ true → ∀ᵐ z ∂P.transport, z ∈ R)
      exact ⟨by rw [law,P.read_false]; exact P.transport_fst,
        by rw [law,P.read_true]; exact P.transport_snd,fun _ => P.transport_ordered⟩
    · unfold transitions
      have he' : ¬true = false := by decide
      rw [ite_eq_right he']
      change ((P.law true).prod (P.law false)).map Prod.fst = P.law true ∧
        ((P.law true).prod (P.law false)).map Prod.snd = P.law false ∧
        (true ≤ false → ∀ᵐ z ∂(P.law true).prod (P.law false), z ∈ R)
      exact ⟨measurePreserving_fst.map_eq,measurePreserving_snd.map_eq,fun h => (by decide : ¬true ≤ false) h |>.elim⟩
    · contradiction

end OrderedBinaryReading

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

abbrev DepBlockName (J : ℕ → Type*) := (j : ℕ) × J j
abbrev DepBlockTape (X : ℕ → Type*) {J : ℕ → Type*} (a : DepBlockName J → ℕ) :=
  (j : ℕ) → (k : J j) → X (a ⟨j,k⟩)
abbrev DepUnusedBlockIndex {J : ℕ → Type*} (a : DepBlockName J → ℕ) :=
  {i : ℕ // i ∉ range a}

@[expose, reducible] noncomputable def depBlockIndexEquiv
    {J : ℕ → Type*} {a : DepBlockName J → ℕ} (ha : Injective a) :
    DepBlockName J ⊕ DepUnusedBlockIndex a ≃ ℕ := by
  let E := (Equiv.sumCongr (Equiv.ofInjective a ha) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (range a))
  have h : (E : DepBlockName J ⊕ DepUnusedBlockIndex a → ℕ) = Sum.elim a Subtype.val := by
    funext s
    cases s <;> rfl
  refine ⟨Sum.elim a Subtype.val,E.symm,?_,?_⟩
  · exact h ▸ E.left_inv
  · exact h ▸ E.right_inv

noncomputable def depBlockFlatten {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {J : ℕ → Type*} {a : DepBlockName J → ℕ} (ha : Injective a) :
    DepBlockTape X a × (((i : DepUnusedBlockIndex a) → X i.1)) ≃ᵐ ((i : ℕ) → X i) :=
  ((MeasurableEquiv.piCurry (fun (j : ℕ) (k : J j) => X (a ⟨j,k⟩))).symm.prodCongr
    (MeasurableEquiv.refl _)).trans <|
      (MeasurableEquiv.sumPiEquivProdPi
        (fun s : DepBlockName J ⊕ DepUnusedBlockIndex a => X (depBlockIndexEquiv ha s))).symm.trans <|
      MeasurableEquiv.piCongrLeft X (depBlockIndexEquiv ha)

theorem depBlockFlatten_at_used {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {J : ℕ → Type*} {a : DepBlockName J → ℕ} (ha : Injective a)
    (z : DepBlockTape X a × (((i : DepUnusedBlockIndex a) → X i.1))) (j : ℕ) (k : J j) :
    depBlockFlatten ha z (a ⟨j,k⟩) = z.1 j k := by
  unfold depBlockFlatten
  change Equiv.piCongrLeft X (depBlockIndexEquiv ha) _
    (depBlockIndexEquiv ha (.inl ⟨j,k⟩)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem depBlockFlatten_at_unused {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {J : ℕ → Type*} {a : DepBlockName J → ℕ} (ha : Injective a)
    (z : DepBlockTape X a × (((i : DepUnusedBlockIndex a) → X i.1))) (i : DepUnusedBlockIndex a) :
    depBlockFlatten ha z i.1 = z.2 i := by
  unfold depBlockFlatten
  change Equiv.piCongrLeft X (depBlockIndexEquiv ha) _
    (depBlockIndexEquiv ha (.inr i)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

noncomputable def depBlockProduct {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {J : ℕ → Type*} (a : DepBlockName J → ℕ) (μ : (i : ℕ) → Measure (X i)) : Measure (DepBlockTape X a) :=
  Measure.infinitePi (fun j => Measure.infinitePi (fun k : J j => μ (a ⟨j,k⟩)))

set_option backward.isDefEq.respectTransparency false in
theorem depBlockFlatten_measurePreserving {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {J : ℕ → Type*} {a : DepBlockName J → ℕ} (ha : Injective a)
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (depBlockFlatten ha)
      ((depBlockProduct a μ).prod (Measure.infinitePi (fun i : DepUnusedBlockIndex a => μ i.1)))
      (Measure.infinitePi μ) := by
  let J₀ := (MeasurableEquiv.piCurry (fun (j : ℕ) (k : J j) => X (a ⟨j,k⟩))).symm
  let K := (MeasurableEquiv.sumPiEquivProdPi
    (fun s : DepBlockName J ⊕ DepUnusedBlockIndex a => X (depBlockIndexEquiv ha s))).symm
  let L := MeasurableEquiv.piCongrLeft X (depBlockIndexEquiv ha)
  let U := Measure.infinitePi (fun i : DepUnusedBlockIndex a => μ i.1)
  let P (i : DepBlockName J ⊕ DepUnusedBlockIndex a) := μ (depBlockIndexEquiv ha i)
  have hJ : (depBlockProduct a μ).map J₀ = Measure.infinitePi (fun i : DepBlockName J => μ (a i)) :=
    Measure.infinitePi_map_piCurry_symm (fun j k => μ (a ⟨j,k⟩))
  have hK : ((Measure.infinitePi (fun i : DepBlockName J => μ (a i))).prod U).map K =
      Measure.infinitePi P :=
    infinitePi_sum_reassemble P
  have hL : (Measure.infinitePi P).map L = Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ (depBlockIndexEquiv ha)
  refine ⟨(depBlockFlatten ha).measurable,?_⟩
  change ((depBlockProduct a μ).prod U).map (L ∘ K ∘ Prod.map J₀ id) = _
  erw [← Measure.map_map L.measurable (K.measurable.comp (J₀.measurable.prodMap measurable_id)),
    ← Measure.map_map K.measurable (J₀.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ J₀.measurable measurable_id,Measure.map_id,hJ,hK,hL]

theorem depBlockFlatten_eventual_relation {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {J : ℕ → Type*}
    {a : DepBlockName J → ℕ} (ha : Injective a)
    [∀ j, Fintype (J j)] (R : (i : ℕ) → X i → X i → Prop) (hRefl : ∀ i x, R i x x)
    (u v : DepBlockTape X a) (w : ((i : DepUnusedBlockIndex a) → X i.1))
    (h : ∀ᶠ j in atTop, ∀ k, R (a ⟨j,k⟩) (u j k) (v j k)) :
    ∀ᶠ i in atTop, R i (depBlockFlatten ha (u,w) i) (depBlockFlatten ha (v,w) i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  let F : Finset (DepBlockName J) := (Finset.range n).sigma (fun j => Finset.univ)
  obtain ⟨m,hm⟩ := (F.image a).exists_nat_subset_range
  refine eventually_atTop.2 ⟨m,?_⟩
  intro i hi
  by_cases hUse : i ∈ range a
  · obtain ⟨⟨j,k⟩,rfl⟩ := hUse
    rw [depBlockFlatten_at_used,depBlockFlatten_at_used]
    have hj : n ≤ j := by
      by_contra! hN
      have hmem : (⟨j,k⟩ : DepBlockName J) ∈ F := by simp [F,Finset.mem_range.mpr hN]
      have hbelow : a ⟨j,k⟩ < m := Finset.mem_range.mp (hm (Finset.mem_image_of_mem a hmem))
      exact (not_lt_of_ge hi) hbelow
    exact hn j hj k
  · rw [depBlockFlatten_at_unused ha (u,w) ⟨i,hUse⟩,depBlockFlatten_at_unused ha (v,w) ⟨i,hUse⟩]
    exact hRefl _ _

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 850000 in
theorem lift_dep_block_pair_to_original_coordinates {X : ℕ → Type*} {C : Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace C] {J : ℕ → Type*} [∀ j, Fintype (J j)]
    {a : DepBlockName J → ℕ}
    (ha : Injective a) (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure C) [IsProbabilityMeasure ν] (R : (i : ℕ) → X i → X i → Prop) (hRefl : ∀ i x, R i x x)
    {S : DepBlockTape X a → DepBlockTape X a} {U : DepBlockTape X a → C}
    (hS : Measurable S) (hU : Measurable U)
    (hMap : (depBlockProduct a μ).map (fun x => (S x,U x)) = (depBlockProduct a μ).prod ν)
    (hOrder : ∀ᵐ x ∂depBlockProduct a μ, ∀ᶠ j in atTop, ∀ k, R (a ⟨j,k⟩) (x j k) (S x j k)) :
    ∃ (S' : ((i : ℕ) → X i) → (i : ℕ) → X i) (U' : ((i : ℕ) → X i) → C),
      Measurable S' ∧ Measurable U' ∧
      (Measure.infinitePi μ).map (fun x => (S' x,U' x)) = (Measure.infinitePi μ).prod ν ∧
      (∀ᵐ x ∂Measure.infinitePi μ, ∀ᶠ j in atTop, R j (x j) (S' x j)) := by
  let B := DepBlockTape X a
  let E := (i : DepUnusedBlockIndex a) → X i.1
  let P := depBlockProduct a μ
  let K := Measure.infinitePi (fun i : DepUnusedBlockIndex a => μ i.1)
  have hP : IsProbabilityMeasure P := by unfold P depBlockProduct; infer_instance
  let F := depBlockFlatten (X := X) ha
  let J₀ (b : B) := (S b,U b)
  have hJ : Measurable J₀ := hS.prodMk hU
  let Z (z : (B × C) × E) := ((z.1.1,z.2),z.1.2)
  have hZ : Measurable Z := by fun_prop
  have hRotate : ((P.prod ν).prod K).map Z = (P.prod K).prod ν := by
    apply Measure.ext_prod₃'
    intro s t u hs ht hu
    rw [Measure.map_apply hZ ((hs.prod ht).prod hu)]
    have hpre : Z ⁻¹' ((s ×ˢ t) ×ˢ u) = (s ×ˢ u) ×ˢ t := by
      ext z
      simp [Z,and_assoc,and_comm]
    rw [hpre]
    simp only [Measure.prod_prod]
    ac_rfl
  let M := Measure.infinitePi μ
  have hF := depBlockFlatten_measurePreserving (X := X) ha μ
  have hInv : M.map F.symm = P.prod K := hF.symm.map_eq
  let S' (x : (i : ℕ) → X i) := F (S (F.symm x).1,(F.symm x).2)
  let U' (x : (i : ℕ) → X i) := U (F.symm x).1
  have hS' : Measurable S' := F.measurable.comp
    ((hS.comp F.symm.measurable.fst).prodMk F.symm.measurable.snd)
  have hU' : Measurable U' := hU.comp F.symm.measurable.fst
  refine ⟨S',U',hS',hU',?_,?_⟩
  · change M.map (Prod.map F id ∘ Z ∘ Prod.map J₀ id ∘ F.symm) = _
    rw [← Measure.map_map (F.measurable.prodMap measurable_id)
      (hZ.comp ((hJ.prodMap measurable_id).comp F.symm.measurable)),
      ← Measure.map_map hZ ((hJ.prodMap measurable_id).comp F.symm.measurable),
      ← Measure.map_map (hJ.prodMap measurable_id) F.symm.measurable,hInv,
      ← Measure.map_prod_map _ _ hJ measurable_id,Measure.map_id,hMap,hRotate,
      ← Measure.map_prod_map _ _ F.measurable measurable_id,hF.map_eq,Measure.map_id]
  · have h₁ : ∀ᵐ z ∂P.prod K, ∀ᶠ j in atTop, ∀ k, R (a ⟨j,k⟩) (z.1 j k) (S z.1 j k) := by
      refine ae_of_ae_map (p := fun b : B => ∀ᶠ j in atTop, ∀ k, R (a ⟨j,k⟩) (b j k) (S b j k))
        measurable_fst.aemeasurable ?_
      simpa only [measurePreserving_fst.map_eq] using hOrder
    have h₂ : ∀ᵐ z ∂M.map F.symm, ∀ᶠ j in atTop,
        R j (F z j) (F (S z.1,z.2) j) := by
      rw [hInv]
      exact h₁.mono fun z h => depBlockFlatten_eventual_relation ha R hRefl z.1 (S z.1) z.2 h
    have h₃ := ae_of_ae_map F.symm.measurable.aemeasurable h₂
    filter_upwards [h₃] with x hx
    simpa only [MeasurableEquiv.apply_symm_apply] using hx

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1100000 in
theorem fair_cube_words_from_binary_readings (d : ℕ → ℕ)
    {X : (j : ℕ) → Fin (d j) → Type*} [∀ j k, MeasurableSpace (X j k)]
    (μ : (j : ℕ) → (k : Fin (d j)) → Measure (X j k)) [∀ j k, IsProbabilityMeasure (μ j k)]
    (R : (j : ℕ) → (k : Fin (d j)) → Set (X j k × X j k))
    (hR : ∀ j k, MeasurableSet (R j k)) (hRef : ∀ j k x, (x,x) ∈ R j k)
    (B : (j : ℕ) → (k : Fin (d j)) → OrderedBinaryReading (μ j k) (R j k)) :
    let W (j : ℕ) := (k : Fin (d j)) → X j k
    let P (j : ℕ) (b : Fin (d j) → Bool) :=
      Measure.infinitePi (fun k : Fin (d j) => (B j k).law (b k))
    let Q (j : ℕ) (b c : Fin (d j) → Bool) : Measure (W j × W j) :=
      (Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))).map unzip
    let read (j : ℕ) (x : W j) (k : Fin (d j)) := (B j k).read (x k)
    (∀ j b, IsProbabilityMeasure (P j b)) ∧ (∀ j b c, IsFiniteMeasure (Q j b c)) ∧
      (∀ j, Measurable (read j)) ∧
      (∀ j b, ∀ᵐ x ∂P j b, read j x = b) ∧
      (∀ j b c, (Q j b c).map Prod.fst = P j b) ∧
      (∀ j b c, (Q j b c).map Prod.snd = P j c) ∧
      (∀ j b c, (∀ k, bitRank (b k) ≤ bitRank (c k)) →
        ∀ᵐ p ∂Q j b c, ∀ k, (p.1 k,p.2 k) ∈ R j k) ∧
      (∀ j, (fairWords (d j)).bind (P j) =
        Measure.infinitePi (fun k : Fin (d j) => fairDigit.bind (B j k).law)) := by
  let W (j : ℕ) := (k : Fin (d j)) → X j k
  let P (j : ℕ) (b : Fin (d j) → Bool) :=
    Measure.infinitePi (fun k : Fin (d j) => (B j k).law (b k))
  let Q₀ (j : ℕ) (b c : Fin (d j) → Bool) :=
    Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))
  let Q (j : ℕ) (b c : Fin (d j) → Bool) : Measure (W j × W j) := (Q₀ j b c).map unzip
  let read (j : ℕ) (x : W j) (k : Fin (d j)) := (B j k).read (x k)
  have hPs (j : ℕ) (k : Fin (d j)) (b : Bool) : IsProbabilityMeasure ((B j k).law b) :=
    (B j k).law_probability b
  have hLocal (j : ℕ) (k : Fin (d j)) (b c : Bool) :=
    (B j k).transition_correct (hR j k) (hRef j k) b c
  have hLs (j : ℕ) (k : Fin (d j)) (b c : Bool) : IsProbabilityMeasure ((B j k).transitions b c) := by
    constructor
    have h := congrArg (fun q : Measure (X j k) => q univ) (hLocal j k b c).1
    change (((B j k).transitions b c).map Prod.fst) univ = ((B j k).law b) univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    exact h.trans (measure_univ (μ := (B j k).law b))
  have hPP (j : ℕ) (b : Fin (d j) → Bool) : IsProbabilityMeasure (P j b) := by
    unfold P; infer_instance
  have hQ₀ (j : ℕ) (b c : Fin (d j) → Bool) : IsProbabilityMeasure (Q₀ j b c) := by
    unfold Q₀; infer_instance
  have hQ (j : ℕ) (b c : Fin (d j) → Bool) : IsFiniteMeasure (Q j b c) := by
    unfold Q; infer_instance
  have hRead (j : ℕ) : Measurable (read j) := Measurable.of_eval fun k =>
    ((B j k).read_measurable).comp (measurable_pi_apply k)
  refine ⟨hPP,hQ,hRead,?_,?_,?_,?_,?_⟩
  · intro j b
    have hCal (k : Fin (d j)) : ∀ᵐ x ∂P j b, read j x k = b k := by
      refine ae_of_ae_map (p := fun x => (B j k).read x = b k)
        (measurable_pi_apply (X := fun k : Fin (d j) => X j k) k).aemeasurable ?_
      change ∀ᵐ x ∂(Measure.infinitePi (fun k : Fin (d j) => (B j k).law (b k))).map
        (fun w => w k), (B j k).read x = b k
      rw [Measure.infinitePi_map_eval]
      exact ae_cond_mem ((B j k).read_measurable (measurableSet_singleton (b k)))
    exact (ae_all_iff.mpr hCal).mono fun _ h => funext h
  · intro j b c
    let F (x : (k : Fin (d j)) → X j k × X j k) := fun k => (x k).1
    have hm (k : Fin (d j)) : Measurable (Prod.fst : X j k × X j k → X j k) := measurable_fst
    change ((Q₀ j b c).map unzip).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_unzip]
    change (Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))).map F = _
    change (Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))).map
      (fun (x : (k : Fin (d j)) → X j k × X j k) k => (x k).1) = _
    rw [Measure.infinitePi_map_pi _ hm]
    exact congrArg Measure.infinitePi (funext fun k => (hLocal j k (b k) (c k)).1)
  · intro j b c
    have hm (k : Fin (d j)) : Measurable (Prod.snd : X j k × X j k → X j k) := measurable_snd
    change ((Q₀ j b c).map unzip).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_unzip]
    change (Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))).map
      (fun (x : (k : Fin (d j)) → X j k × X j k) k => (x k).2) = _
    rw [Measure.infinitePi_map_pi _ hm]
    exact congrArg Measure.infinitePi (funext fun k => (hLocal j k (b k) (c k)).2.1)
  · intro j b c h
    have hMe : MeasurableSet {z : W j × W j | ∀ k, (z.1 k,z.2 k) ∈ R j k} := by
      have he : {z : W j × W j | ∀ k, (z.1 k,z.2 k) ∈ R j k} =
          ⋂ k : Fin (d j), (fun z : W j × W j => (z.1 k,z.2 k)) ⁻¹' R j k := by
        ext z; simp
      rw [he]
      exact MeasurableSet.iInter fun k => (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)) (hR j k)
    change ∀ᵐ z ∂(Q₀ j b c).map unzip, ∀ k, (z.1 k,z.2 k) ∈ R j k
    rw [ae_map_iff measurable_unzip.aemeasurable hMe]
    apply ae_all_iff.mpr
    intro k
    refine ae_of_ae_map (μ := Q₀ j b c) (p := fun x => x ∈ R j k)
      (measurable_pi_apply (X := fun k : Fin (d j) => X j k × X j k) k).aemeasurable ?_
    change ∀ᵐ x ∂(Measure.infinitePi (fun k : Fin (d j) => (B j k).transitions (b k) (c k))).map
      (fun z => z k), x ∈ R j k
    rw [Measure.infinitePi_map_eval]
    have hb : b k ≤ c k := by
      have hbc := h k
      cases hb : b k <;> cases hc : c k <;> simp [bitRank,hb,hc] at hbc ⊢
    exact (hLocal j k (b k) (c k)).2.2 hb
  · intro j
    change (fairWords (d j)).bind (P j) = _
    have he : fairWords (d j) = Measure.infinitePi (fun _ : Fin (d j) => fairDigit) := by
      rw [Measure.infinitePi_eq_pi]
      exact uniform_word_eq_pi _
    rw [he]
    exact finite_independent_word_mixture (fun _ : Fin (d j) => fairDigit) (fun k => (B j k).law)

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 950000 in
theorem fair_reference_of_ordered_binary_sequence {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (R : (i : ℕ) → Set (X i × X i)) (hR : ∀ i, MeasurableSet (R i))
    (hRef : ∀ i x, (x,x) ∈ R i)
    (B : (i : ℕ) → OrderedBinaryReading (μ i) (R i)) :
    let reference := Measure.infinitePi (fun i => fairDigit.bind (B i).law)
    ∃ (S : (∀ i, X i) → (∀ i, X i)) (U : (∀ i, X i) → ℝ),
      Measurable S ∧ Measurable U ∧
      reference.map (fun x => (S x,U x)) = reference.prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂reference, ∀ᶠ i in atTop, (x i,S x i) ∈ R i) := by
  let d := sparseFairLength
  let a : (j : ℕ) × Fin (d j) → ℕ := sparseDigitAddress.symm
  have ha : Injective a := sparseDigitAddress.symm.injective
  let Xb (j : ℕ) (k : Fin (d j)) := X (a ⟨j,k⟩)
  let Z (j : ℕ) := (k : Fin (d j)) → Xb j k
  let μb (j : ℕ) (k : Fin (d j)) := μ (a ⟨j,k⟩)
  let Rb (j : ℕ) (k : Fin (d j)) := R (a ⟨j,k⟩)
  let Bb (j : ℕ) (k : Fin (d j)) := B (a ⟨j,k⟩)
  have hμb (j : ℕ) (k : Fin (d j)) : IsProbabilityMeasure (μb j k) := by
    unfold μb; infer_instance
  have hs (j : ℕ) : StandardBorelSpace (Z j) := by unfold Z Xb; infer_instance
  have hn (j : ℕ) : Nonempty (Z j) := by unfold Z Xb; infer_instance
  let P (j : ℕ) (b : Fin (d j) → Bool) :=
    Measure.infinitePi (fun k : Fin (d j) => (Bb j k).law (b k))
  let Q (j : ℕ) (b c : Fin (d j) → Bool) : Measure (Z j × Z j) :=
    (Measure.infinitePi (fun k : Fin (d j) => (Bb j k).transitions (b k) (c k))).map unzip
  let read (j : ℕ) (x : Z j) (k : Fin (d j)) := (Bb j k).read (x k)
  have hpack := fair_cube_words_from_binary_readings d μb Rb
    (fun j k => hR (a ⟨j,k⟩)) (fun j k x => hRef (a ⟨j,k⟩) x) Bb
  obtain ⟨hP,hQ,hRead,hCal,hQ₁,hQ₂,hOrd,hMix⟩ := hpack
  let C (j : ℕ) := booleanSymmetricChains (d j)
  let Cm : (j : ℕ) → MeasurableSpace (ChainKey (C j)) := fun _ => ⊤
  have Cmc (j : ℕ) : MeasurableSingletonClass (ChainKey (C j)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let Rword (j : ℕ) := {p : Z j × Z j | ∀ k : Fin (d j), (p.1 k,p.2 k) ∈ Rb j k}
  have hWord (j : ℕ) : MeasurableSet (Rword j) := by
    have he : Rword j = ⋂ k : Fin (d j),
        (fun p : Z j × Z j => (p.1 k,p.2 k)) ⁻¹' Rb j k := by ext p; simp [Rword]
    rw [he]
    exact MeasurableSet.iInter fun k => (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)) (hR (a ⟨j,k⟩))
  obtain ⟨S,U,hS,hU,hLaw,hOrder⟩ := fair_conditioned_physical_forward_pair d C sparseFair_summable
    P read hRead hCal Q hQ₁ hQ₂ Rword hWord hOrd
  let ν (i : ℕ) := fairDigit.bind (B i).law
  have hν (i : ℕ) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasure_bind (measurable_of_countable ((B i).law)).aemeasurable
      (ae_of_all _ fun _ => (B i).law_probability _)
  have hRefEq : Measure.infinitePi (fun j => (fairWords (d j)).bind (P j)) =
      depBlockProduct a ν := congrArg Measure.infinitePi (funext hMix)
  rw [hRefEq] at hLaw hOrder
  exact lift_dep_block_pair_to_original_coordinates ha ν ConditionalRead.uniformReal
    (fun i x y => (x,y) ∈ R i) hRef hS hU hLaw hOrder

#print axioms fair_reference_of_ordered_binary_sequence

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem lift_label_submeasure {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure A)
    {read : X → A} (hr : Measurable read) (hν : ν ≤ μ.map read) :
    ∃ η, η ≤ μ ∧ η.map read = ν := by
  let γ := μ.map read
  let d := ν.rnDeriv γ
  let η := μ.withDensity (d ∘ read)
  have hγ : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
  have hνf : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hCap : ∀ᵐ z ∂γ, d z ≤ 1 := Measure.rnDeriv_le_one_of_le hν
  refine ⟨η,?_,?_⟩
  · change μ.withDensity (d ∘ read) ≤ μ
    calc
      μ.withDensity (d ∘ read) ≤ μ.withDensity 1 :=
        withDensity_mono (ae_of_ae_map hr.aemeasurable hCap)
      _ = μ := withDensity_one
  · rw [← Measure.withDensity_rnDeriv_eq ν γ hν.absolutelyContinuous]
    ext S hS
    change (μ.withDensity (d ∘ read)).map read S = γ.withDensity d S
    rw [Measure.map_apply hr hS,withDensity_apply _ (hr hS),withDensity_apply _ hS]
    change ∫⁻ x in read ⁻¹' S, d (read x) ∂μ = ∫⁻ z in S, d z ∂(μ.map read)
    rw [Measure.restrict_map hr hS]
    exact (lintegral_map hd hr).symm

theorem couple_over_equal_label {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableEq A] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → A} {g : Y → A}
    (hf : Measurable f) (hg : Measurable g) (hEq : μ.map f = ν.map g) :
    ∃ Q : Measure (X × Y), Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
      (∀ᵐ w ∂Q, f w.1 = g w.2) := by
  let μa := ConditionalRead.observationLaw μ f
  let νa := ConditionalRead.observationLaw ν g
  have hm : Measurable (fun x => (f x,x)) := hf.prodMk measurable_id
  have hn : Measurable (fun y => (g y,y)) := hg.prodMk measurable_id
  have hmF : μa.fst = μ.map f := ConditionalRead.observationLaw_fst μ hf
  have hnF : νa.fst = ν.map g := ConditionalRead.observationLaw_fst ν hg
  obtain ⟨u,hu,huL⟩ := ConditionalRead.exists_standardBorel_replay μa
  obtain ⟨v,hv,hvL⟩ := ConditionalRead.exists_standardBorel_replay νa
  let D := (μ.map f).prod ConditionalRead.uniformReal
  let F (z : A × ℝ) := (u z,v z)
  have hF : Measurable F := hu.prodMk hv
  have huLaw : D.map (fun z => (z.1,u z)) = μa := by
    rw [hmF] at huL
    exact huL
  have hvLaw : D.map (fun z => (z.1,v z)) = νa := by
    rw [hnF,← hEq] at hvL
    exact hvL
  have huEq : ∀ᵐ z ∂D, z.1 = f (u z) := by
    refine ae_of_ae_map (μ := D) (p := fun z => z.1 = f z.2)
      (measurable_fst.prodMk hu).aemeasurable ?_
    rw [huLaw]
    change ∀ᵐ z ∂μ.map (fun x => (f x,x)), z.1 = f z.2
    have he : MeasurableSet {z : A × X | z.1 = f z.2} :=
      measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
    rw [ae_map_iff hm.aemeasurable he]
    exact ae_of_all _ fun _ => rfl
  have hvEq : ∀ᵐ z ∂D, z.1 = g (v z) := by
    refine ae_of_ae_map (μ := D) (p := fun z => z.1 = g z.2)
      (measurable_fst.prodMk hv).aemeasurable ?_
    rw [hvLaw]
    change ∀ᵐ z ∂ν.map (fun y => (g y,y)), z.1 = g z.2
    have he : MeasurableSet {z : A × Y | z.1 = g z.2} :=
      measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
    rw [ae_map_iff hn.aemeasurable he]
    exact ae_of_all _ fun _ => rfl
  refine ⟨D.map F,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst hF]
    change D.map (Prod.snd ∘ (fun z => (z.1,u z))) = μ
    rw [← Measure.map_map measurable_snd (measurable_fst.prodMk hu),huLaw]
    change (μ.map (fun x => (f x,x))).map Prod.snd = μ
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hF]
    change D.map (Prod.snd ∘ (fun z => (z.1,v z))) = ν
    rw [← Measure.map_map measurable_snd (measurable_fst.prodMk hv),hvLaw]
    change (ν.map (fun y => (g y,y))).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hn]
    exact Measure.map_id
  · have he : MeasurableSet {w : X × Y | f w.1 = g w.2} :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
    rw [ae_map_iff hF.aemeasurable he]
    filter_upwards [huEq,hvEq] with z hz hz'
    exact hz.symm.trans hz'

theorem common_label_subcoupling {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableEq A] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → A} {g : Y → A}
    (hf : Measurable f) (hg : Measurable g) (γ : Measure A)
    (hμ : γ ≤ μ.map f) (hν : γ ≤ ν.map g) :
    ∃ Q : Measure (X × Y), Q.map Prod.fst ≤ μ ∧ Q.map Prod.snd ≤ ν ∧
      Q.map (f ∘ Prod.fst) = γ ∧ Q.map (g ∘ Prod.snd) = γ ∧
      (∀ᵐ w ∂Q, f w.1 = g w.2) := by
  obtain ⟨α,hα,hαmap⟩ := lift_label_submeasure μ γ hf hμ
  obtain ⟨β,hβ,hβmap⟩ := lift_label_submeasure ν γ hg hν
  have hαf : IsFiniteMeasure α := isFiniteMeasure_of_le _ hα
  have hβf : IsFiniteMeasure β := isFiniteMeasure_of_le _ hβ
  obtain ⟨Q,hQα,hQβ,hQ⟩ := couple_over_equal_label α β hf hg (hαmap.trans hβmap.symm)
  refine ⟨Q,hQα ▸ hα,hQβ ▸ hβ,?_,?_,hQ⟩
  · rw [← Measure.map_map hf measurable_fst,hQα,hαmap]
  · rw [← Measure.map_map hg measurable_snd,hQβ,hβmap]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 900000 in

theorem maximal_label_subcoupling {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableEq A] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : X → A} {g : Y → A}
    (hf : Measurable f) (hg : Measurable g) :
    ∃ Q : Measure (X × Y), Q.map Prod.fst ≤ μ ∧ Q.map Prod.snd ≤ ν ∧
      ((μ - Q.map Prod.fst).map f) ⟂ₘ ((ν - Q.map Prod.snd).map g) ∧
      (∀ᵐ w ∂Q, f w.1 = g w.2) := by
  let γ := μ.map f ⊓ ν.map g
  have hγ₁ : γ ≤ μ.map f := inf_le_left
  have hγ₂ : γ ≤ ν.map g := inf_le_right
  obtain ⟨Q,h₁,h₂,hm₁,hm₂,hQ⟩ := common_label_subcoupling μ ν hf hg γ hγ₁ hγ₂
  have hFin : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγ₁
  have hFin₁ : IsFiniteMeasure (Q.map Prod.fst) := isFiniteMeasure_of_le _ h₁
  have hFin₂ : IsFiniteMeasure (Q.map Prod.snd) := isFiniteMeasure_of_le _ h₂
  let a := (μ - Q.map Prod.fst).map f
  let b := (ν - Q.map Prod.snd).map g
  have ha : a + γ = μ.map f := by
    have h := congrArg (fun ξ : Measure X => ξ.map f) (Measure.sub_add_cancel_of_le h₁)
    change (((μ - Q.map Prod.fst) + Q.map Prod.fst).map f = μ.map f) at h
    rw [Measure.map_add _ _ hf,Measure.map_map hf measurable_fst,hm₁] at h
    exact h
  have hb : b + γ = ν.map g := by
    have h := congrArg (fun ξ : Measure Y => ξ.map g) (Measure.sub_add_cancel_of_le h₂)
    change (((ν - Q.map Prod.snd) + Q.map Prod.snd).map g = ν.map g) at h
    rw [Measure.map_add _ _ hg,Measure.map_map hg measurable_snd,hm₂] at h
    exact h
  refine ⟨Q,h₁,h₂,Measure.mutuallySingular_iff_disjoint.mpr ?_,hQ⟩
  change Disjoint a b
  rw [disjoint_iff_inf_le]
  let d := a ⊓ b
  have hda : d ≤ a := inf_le_left
  have hdb : d ≤ b := inf_le_right
  have hd₁ : d + γ ≤ μ.map f := (add_le_add_left hda γ).trans ha.le
  have hd₂ : d + γ ≤ ν.map g := (add_le_add_left hdb γ).trans hb.le
  have hd : d + γ ≤ γ := le_inf hd₁ hd₂
  change d ≤ 0
  apply Measure.le_iff.2
  intro s hs
  have hds : (d + γ) s ≤ γ s := Measure.le_iff.1 hd s hs
  rw [Measure.add_apply] at hds
  change d s ≤ 0
  exact ENNReal.le_of_add_le_add_right (measure_ne_top γ s) (by simpa only [zero_add] using hds)

theorem sum_budget_of_steps {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p r : ℕ → Measure X) (hr0 : r 0 = μ)
    (hr : ∀ n, r (n+1) + p n = r n) :
    Measure.sum p ≤ μ ∧ ∀ n, μ - Measure.sum p ≤ r n := by
  have he (n : ℕ) : r n + (∑ k ∈ Finset.range n, p k) = μ := by
    induction n with
    | zero => simpa using hr0
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm, hr, ih]
  have hp (n : ℕ) : (∑ k ∈ Finset.range n, p k) ≤ μ := by
    rw [← he n]
    exact Measure.le_add_left le_rfl
  refine ⟨?_,?_⟩
  · apply Measure.le_iff.2
    intro s hs
    rw [Measure.sum_apply _ hs,ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    simpa only [Measure.finsetSum_apply] using Measure.le_iff.1 (hp n) s hs
  · intro n
    apply Measure.sub_le_of_le_add
    rw [← he n]
    apply add_le_add_right
    apply Measure.le_iff.2
    intro s hs
    rw [Measure.finsetSum_apply, Measure.sum_apply _ hs]
    exact ENNReal.sum_le_tsum _

theorem exhaust_common_readouts {X Y : Type*} {A : ℕ → Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableEq (A n)] [StandardBorelSpace X] [StandardBorelSpace Y]
    [Nonempty X] [Nonempty Y] (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : (n : ℕ) → X → A n) (g : (n : ℕ) → Y → A n)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n)) :
    ∃ Q : Measure (X × Y), Q.map Prod.fst ≤ μ ∧ Q.map Prod.snd ≤ ν ∧
      (∀ n, ((μ - Q.map Prod.fst).map (f n)) ⟂ₘ ((ν - Q.map Prod.snd).map (g n))) ∧
      (∀ᵐ w ∂Q, ∃ n, f n w.1 = g n w.2) := by
  classical
  let R := {p : Measure X × Measure Y // p.1 ≤ μ ∧ p.2 ≤ ν}
  have hs (n : ℕ) (p : R) : ∃ Q : Measure (X × Y),
      Q.map Prod.fst ≤ p.1.1 ∧ Q.map Prod.snd ≤ p.1.2 ∧
      ((p.1.1 - Q.map Prod.fst).map (f n)) ⟂ₘ ((p.1.2 - Q.map Prod.snd).map (g n)) ∧
      (∀ᵐ w ∂Q, f n w.1 = g n w.2) := by
    have h₁ : IsFiniteMeasure p.1.1 := isFiniteMeasure_of_le _ p.2.1
    have h₂ : IsFiniteMeasure p.1.2 := isFiniteMeasure_of_le _ p.2.2
    exact maximal_label_subcoupling p.1.1 p.1.2 (hf n) (hg n)
  choose M hM₁ hM₂ hMS hMA using hs
  let r : ℕ → R := Nat.rec ⟨(μ,ν),le_rfl,le_rfl⟩ fun n p =>
    ⟨(p.1.1 - (M n p).map Prod.fst,p.1.2 - (M n p).map Prod.snd),
      Measure.sub_le.trans p.2.1,Measure.sub_le.trans p.2.2⟩
  let V (n : ℕ) := M n (r n)
  let p₁ (n : ℕ) := (V n).map Prod.fst
  let p₂ (n : ℕ) := (V n).map Prod.snd
  let r₁ (n : ℕ) := (r n).1.1
  let r₂ (n : ℕ) := (r n).1.2
  have hs₁ (n : ℕ) : r₁ (n+1) + p₁ n = r₁ n := by
    have h : p₁ n ≤ r₁ n := hM₁ n (r n)
    have hFin : IsFiniteMeasure (p₁ n) := isFiniteMeasure_of_le _ (h.trans (r n).2.1)
    exact Measure.sub_add_cancel_of_le h
  have hs₂ (n : ℕ) : r₂ (n+1) + p₂ n = r₂ n := by
    have h : p₂ n ≤ r₂ n := hM₂ n (r n)
    have hFin : IsFiniteMeasure (p₂ n) := isFiniteMeasure_of_le _ (h.trans (r n).2.2)
    exact Measure.sub_add_cancel_of_le h
  obtain ⟨hP₁,hR₁⟩ := sum_budget_of_steps μ p₁ r₁ rfl hs₁
  obtain ⟨hP₂,hR₂⟩ := sum_budget_of_steps ν p₂ r₂ rfl hs₂
  let Q := Measure.sum V
  have hQ₁ : Q.map Prod.fst = Measure.sum p₁ := Measure.map_sum measurable_fst.aemeasurable
  have hQ₂ : Q.map Prod.snd = Measure.sum p₂ := Measure.map_sum measurable_snd.aemeasurable
  refine ⟨Q,hQ₁.symm ▸ hP₁,hQ₂.symm ▸ hP₂,?_,?_⟩
  · intro n
    rw [hQ₁,hQ₂]
    have hS : (r₁ (n+1)).map (f n) ⟂ₘ (r₂ (n+1)).map (g n) := hMS n (r n)
    exact hS.mono (Measure.map_mono (hR₁ (n+1)) (hf n))
      (Measure.map_mono (hR₂ (n+1)) (hg n))
  · apply Measure.ae_sum_iff.mpr
    intro n
    filter_upwards [hMA n (r n)] with w hw
    exact ⟨n,hw⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem measurable_productRestriction {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (L : Set I) :
    Measurable (L.domRestrict : (∀ i, X i) → (i : L) → X i) :=
  Measurable.of_eval fun i => measurable_pi_apply i.1

set_option maxHeartbeats 800000 in

theorem disjoint_box_tail_independent {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : I) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset I) (t : (i : I) → Set (X i)) (ht : ∀ i, MeasurableSet (t i))
    (L : Set I) (hd : ∀ i ∈ s, i ∉ L) (U : Set ((i : L) → X i)) (hU : MeasurableSet U) :
    Measure.infinitePi μ (Set.pi (s : Set I) t ∩ L.domRestrict ⁻¹' U) =
      Measure.infinitePi μ (Set.pi (s : Set I) t) *
        Measure.infinitePi μ (L.domRestrict ⁻¹' U) := by
  classical
  let P := Measure.infinitePi μ
  let B := Set.pi (s : Set I) t
  let c := P B
  have hm := measurable_productRestriction (X := X) L
  have hB : MeasurableSet B := MeasurableSet.pi s.countable_toSet fun i _ => ht i
  have hU' : MeasurableSet (L.domRestrict ⁻¹' U) := hm hU
  change P (B ∩ L.domRestrict ⁻¹' U) = c * P (L.domRestrict ⁻¹' U)
  by_cases hc : c = 0
  · rw [hc,zero_mul]
    exact measure_mono_null inter_subset_left hc
  have hct : c ≠ ∞ := measure_ne_top P B
  let η : Measure (∀ i, X i) := c⁻¹ • P.restrict B
  let T := Measure.infinitePi (fun i : L => μ i)
  have hMap : η.map L.domRestrict = T := by
    apply Measure.eq_infinitePi
    intro u v hv
    let e (i : I) : Set (X i) := if h : i ∈ L then v ⟨i,h⟩ else Set.univ
    let a (i : I) : Set (X i) := if i ∈ L then e i else t i
    let q : Finset I := u.image Subtype.val
    have hdq : ∀ i ∈ q, i ∈ L := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hsq : Disjoint s q := Finset.disjoint_left.2 fun i hi hi' => hd i hi (hdq i hi')
    have hE : L.domRestrict ⁻¹' Set.pi (u : Set L) v ∩ B = Set.pi ((q ∪ s : Finset I) : Set I) a := by
      rw [Finset.domRestrict_preimage]
      change Set.pi (q : Set I) e ∩ Set.pi (s : Set I) t = Set.pi ((q ∪ s : Finset I) : Set I) a
      rw [Finset.coe_union]
      ext w
      constructor
      · rintro ⟨hwq,hws⟩ i (hi | hi)
        · simpa only [a,ite_eq_left (hdq i hi)] using hwq i hi
        · simpa only [a,ite_eq_right (hd i hi)] using hws i hi
      · intro hw
        refine ⟨fun i hi => ?_,fun i hi => ?_⟩
        · simpa only [a,ite_eq_left (hdq i hi)] using hw i (Or.inl hi)
        · simpa only [a,ite_eq_right (hd i hi)] using hw i (Or.inr hi)
    have ha (i : I) : MeasurableSet (a i) := by
      by_cases h : i ∈ L
      · simpa [a,e,h] using hv ⟨i,h⟩
      · simpa [a,h] using ht i
    rw [Measure.map_apply hm (MeasurableSet.pi u.countable_toSet fun i _ => hv i)]
    change (c⁻¹ • P.restrict B) (L.domRestrict ⁻¹' Set.pi (u : Set L) v) = _
    rw [Measure.smul_apply, smul_eq_mul,Measure.restrict_apply
      (hm (MeasurableSet.pi u.countable_toSet fun i _ => hv i)),hE,
      Measure.infinitePi_pi μ (fun i _ => ha i),Finset.prod_union hsq.symm]
    have hQ : ∏ i ∈ q, μ i (a i) = ∏ i ∈ u, μ i (v i) := by
      rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
      apply Finset.prod_congr rfl
      intro i hi
      simp [a,e,i.property]
    have hS : ∏ i ∈ s, μ i (a i) = c := by
      change ∏ i ∈ s, μ i (a i) = Measure.infinitePi μ (Set.pi (s : Set I) t)
      rw [Measure.infinitePi_pi μ (fun i _ => ht i)]
      apply Finset.prod_congr rfl
      intro i hi
      simp [a,hd i hi]
    rw [hQ,hS,mul_comm _ c,← mul_assoc,ENNReal.inv_mul_cancel hc hct,one_mul]
  have hOrig : P.map L.domRestrict = T := Measure.infinitePi_map_restrict' μ
  have hEval := congrArg (fun ξ : Measure ((i : L) → X i) => ξ U) (hMap.trans hOrig.symm)
  change η.map L.domRestrict U = P.map L.domRestrict U at hEval
  rw [Measure.map_apply hm hU,Measure.map_apply hm hU] at hEval
  change (c⁻¹ • P.restrict B) (L.domRestrict ⁻¹' U) = P (L.domRestrict ⁻¹' U) at hEval
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hU',inter_comm] at hEval
  rw [← hEval,← mul_assoc,ENNReal.mul_inv_cancel hc hct,one_mul]

@[instance_reducible] def productTailField {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (n : ℕ) :
    MeasurableSpace (∀ i, X i) :=
  MeasurableSpace.comap ((Ici n).domRestrict : (∀ i, X i) → (i : Ici n) → X i)
    inferInstance

theorem productTailField_antitone {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] :
    Antitone (productTailField (X := X)) := by
  intro n m hnm S hS
  obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  let sub (w : (i : Ici n) → X i) (j : Ici m) := w ⟨j.1,hnm.trans j.2⟩
  have hSub : Measurable sub := Measurable.of_eval fun _ => measurable_pi_apply _
  exact MeasurableSpace.measurableSet_comap.mpr ⟨sub ⁻¹' B,hSub hB,rfl⟩

set_option maxHeartbeats 800000 in

theorem actual_product_tail_zero_one {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (E : Set (∀ i, X i)) (hE : ∀ n, MeasurableSet[productTailField (X := X) n] E) :
    Measure.infinitePi μ E = 0 ∨ Measure.infinitePi μ Eᶜ = 0 := by
  classical
  let P := Measure.infinitePi μ
  let c := P E
  by_cases hc : c = 0
  · exact Or.inl hc
  have hct : c ≠ ∞ := measure_ne_top P E
  have hMe : MeasurableSet E := by
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hE 0)
    exact measurable_productRestriction _ hB
  let η : Measure (∀ i, X i) := c⁻¹ • P.restrict E
  have hEq : η = P := by
    apply Measure.eq_infinitePi
    intro s t ht
    obtain ⟨n,hn⟩ := s.exists_nat_subset_range
    obtain ⟨B,hB,hBE⟩ := MeasurableSpace.measurableSet_comap.mp (hE n)
    have hDis (i : ℕ) (hi : i ∈ s) : i ∉ Ici n :=
      not_le.mpr (Finset.mem_range.mp (hn hi))
    have hInd := disjoint_box_tail_independent μ s t ht (Ici n) hDis B hB
    rw [hBE] at hInd
    change P (Set.pi (s : Set ℕ) t ∩ E) = P (Set.pi (s : Set ℕ) t) * c at hInd
    change (c⁻¹ • P.restrict E) (Set.pi (s : Set ℕ) t) = _
    rw [Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
      hInd,mul_comm _ c,← mul_assoc,ENNReal.inv_mul_cancel hc hct,one_mul,
      Measure.infinitePi_pi μ (fun i _ => ht i)]
  have hOne : c = 1 := by
    have hEval := congrArg (fun ξ : Measure (∀ i, X i) => ξ E) hEq
    change (c⁻¹ • P.restrict E) E = c at hEval
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hMe,inter_self,
      show P E = c from rfl,ENNReal.inv_mul_cancel hc hct] at hEval
    exact hEval.symm
  right
  change P Eᶜ = 0
  rw [measure_compl hMe hct,measure_univ,show P E = 1 from hOne,tsub_self]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem reverse_field_separator_contradiction {A : Type*} [MeasurableSpace A]
    (ν α β : Measure A) (m : Nat → MeasurableSpace A) (hMono : Antitone m)
    (hZeroOne : ∀ S : Set A, (∀ n, MeasurableSet[m n] S) → ν S = 0 ∨ ν Sᶜ = 0)
    (hα : α ≪ ν) (hβ : β ≪ ν)
    (hSep : ∀ n, ∃ S : Set A, MeasurableSet[m n] S ∧ α Sᶜ = 0 ∧ β S = 0) :
    α = 0 ∨ β = 0 := by
  choose S hS using hSep
  let E : Set A := ⋂ n : Nat, ⋃ j : Nat, S (n+j)
  have hE (k : Nat) : MeasurableSet[m k] E := by
    have e : E = ⋂ n : Nat, ⋃ j : Nat, S (k+n+j) := by
      ext x
      simp only [E,Set.mem_iInter,Set.mem_iUnion]
      constructor
      · intro hx n
        exact hx (k+n)
      · intro hx n
        obtain ⟨j,hj⟩ := hx n
        exact ⟨k+j,by simpa only [Nat.add_assoc,Nat.add_comm k n] using hj⟩
    rw [e]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j => ?_
    have hknj : k ≤ k+n+j := by omega
    exact hMono hknj _ (hS (k+n+j)).1
  have haU (n : Nat) : α (⋃ j : Nat, S (n+j))ᶜ = 0 := by
    apply measure_mono_null _ (hS n).2.1
    apply compl_subset_compl.mpr
    exact fun x hx => mem_iUnion.2 ⟨0,by simpa only [Nat.add_zero] using hx⟩
  have haE : α Eᶜ = 0 := by
    unfold E
    rw [compl_iInter]
    exact measure_iUnion_null haU
  have hbE : β E = 0 := by
    apply measure_mono_null (iInter_subset _ 0)
    exact measure_iUnion_null (fun j => (hS (0+j)).2.2)
  rcases hZeroOne E hE with he|he
  · left
    have hz : α E = 0 := hα he
    apply Measure.measure_univ_eq_zero.mp
    rw [← union_compl_self E]
    exact measure_union_null hz haE
  · right
    have hz : β Eᶜ = 0 := hβ he
    apply Measure.measure_univ_eq_zero.mp
    rw [← union_compl_self E]
    exact measure_union_null hbE hz

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem couple_eventually_equal_of_product_ac {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    [StandardBorelSpace (∀ i, X i)] [Nonempty (∀ i, X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (α β : Measure (∀ i, X i)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : α ≪ Measure.infinitePi μ) (hβ : β ≪ Measure.infinitePi μ)
    (hmass : α univ = β univ) :
    ∃ Q : Measure ((∀ i, X i) × (∀ i, X i)), Q.map Prod.fst = α ∧ Q.map Prod.snd = β ∧
      (∀ᵐ w ∂Q, ∃ n : ℕ, ∀ i ≥ n, w.1 i = w.2 i) := by
  classical
  let f (n : ℕ) (x : ∀ i, X i) := (Ici n).domRestrict x
  have hF (n : ℕ) : Measurable (f n) := measurable_productRestriction _
  have hEq (n : ℕ) : MeasurableEq ((i : Ici n) → X i) := by
    let Y := (i : Ici n) → X i
    have he : diagonal Y = ⋂ i : Ici n, {z : Y × Y | z.1 i = z.2 i} := by
      ext z
      simp only [mem_diagonal_iff,mem_iInter,mem_ofPred_eq]
      exact ⟨congrFun,funext⟩
    constructor
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  obtain ⟨Q,hQα,hQβ,hSep,hQ⟩ := @exhaust_common_readouts _ _ _ _ _ _ hEq _ _ _ _ α β _ _ f f hF hF
  let a := α - Q.map Prod.fst
  let b := β - Q.map Prod.snd
  have hA : a ≪ Measure.infinitePi μ := Measure.sub_le.absolutelyContinuous.trans hα
  have hB : b ≪ Measure.infinitePi μ := Measure.sub_le.absolutelyContinuous.trans hβ
  have hS (n : ℕ) : ∃ S : Set (∀ i, X i),
      MeasurableSet[productTailField (X := X) n] S ∧ a Sᶜ = 0 ∧ b S = 0 := by
    have h : a.map (f n) ⟂ₘ b.map (f n) := hSep n
    obtain ⟨T,hT,ha,hb⟩ := h.symm
    exact ⟨(f n) ⁻¹' T,⟨T,hT,rfl⟩,by rwa [← preimage_compl,← Measure.map_apply (hF n) hT.compl],
      by rwa [← Measure.map_apply (hF n) hT]⟩
  have hz : a = 0 ∨ b = 0 := reverse_field_separator_contradiction (Measure.infinitePi μ) a b
    (productTailField (X := X)) productTailField_antitone (actual_product_tail_zero_one μ)
    hA hB hS
  have hQFin₁ : IsFiniteMeasure (Q.map Prod.fst) := isFiniteMeasure_of_le _ hQα
  have hQFin₂ : IsFiniteMeasure (Q.map Prod.snd) := isFiniteMeasure_of_le _ hQβ
  have hab : a univ = b univ := by
    change (α - Q.map Prod.fst) univ = (β - Q.map Prod.snd) univ
    rw [Measure.sub_apply MeasurableSet.univ hQα,Measure.sub_apply MeasurableSet.univ hQβ,
      hmass,Measure.map_apply measurable_fst MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,preimage_univ]
  have haz : a = 0 := hz.elim id fun hb => Measure.measure_univ_eq_zero.mp (by simp [hab,hb])
  have hbz : b = 0 := Measure.measure_univ_eq_zero.mp (by rw [← hab,haz]; rfl)
  have hQa : Q.map Prod.fst = α := by
    have h := Measure.sub_add_cancel_of_le hQα
    change a + Q.map Prod.fst = α at h
    simpa only [haz,zero_add] using h
  have hQb : Q.map Prod.snd = β := by
    have h := Measure.sub_add_cancel_of_le hQβ
    change b + Q.map Prod.snd = β at h
    simpa only [hbz,zero_add] using h
  refine ⟨Q,hQa,hQb,hQ.mono ?_⟩
  rintro w ⟨n,hn⟩
  exact ⟨n,fun i hi => congrFun hn ⟨i,hi⟩⟩

theorem sample_eventually_equal_of_product_ac {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    [StandardBorelSpace (∀ i, X i)] [Nonempty (∀ i, X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (α β : Measure (∀ i, X i)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : α ≪ Measure.infinitePi μ) (hβ : β ≪ Measure.infinitePi μ)
    (hmass : α univ = β univ) :
    ∃ H : ((∀ i, X i) × ℝ) → (∀ i, X i), Measurable H ∧
      ((α.prod ConditionalRead.uniformReal).map (fun z => (z.1,H z))).map Prod.snd = β ∧
      (∀ᵐ z ∂α.prod ConditionalRead.uniformReal, ∃ n : ℕ, ∀ i ≥ n, z.1 i = H z i) := by
  obtain ⟨Q,hQ₁,hQ₂,hQ⟩ := couple_eventually_equal_of_product_ac μ α β hα hβ hmass
  have hFin : IsFiniteMeasure Q := by
    constructor
    have h := congrArg (fun ξ : Measure (∀ i, X i) => ξ univ) hQ₁
    change Q.map Prod.fst univ = α univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    exact h.trans_lt (measure_lt_top α univ)
  obtain ⟨H,hH,hLaw⟩ := ConditionalRead.exists_standardBorel_replay Q
  change (Q.map Prod.fst |>.prod ConditionalRead.uniformReal).map (fun z => (z.1,H z)) = Q at hLaw
  rw [hQ₁] at hLaw
  refine ⟨H,hH,hLaw.symm ▸ hQ₂,?_⟩
  refine ae_of_ae_map (p := fun w => ∃ n : ℕ, ∀ i ≥ n, w.1 i = w.2 i)
    (measurable_fst.prodMk hH).aemeasurable ?_
  rwa [hLaw]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal Topology
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem atom_hit_by_rational_quantile {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × ℝ)) (a : A) (x : ℝ)
    (hx : ConditionalRead.conditionalReal ρ a {x} ≠ 0) :
    ∃ q : ℚ, ConditionalRead.quantile (ConditionalRead.cdf ρ) (a,(q : ℝ)) = x := by
  let F := ConditionalRead.cdf ρ a
  have hg : leftLim F x < F x := by
    change F.measure {x} ≠ 0 at hx
    rw [StieltjesFunction.measure_singleton,ne_eq,ENNReal.ofReal_eq_zero,not_le,sub_pos] at hx
    exact hx
  have hlo (y : ℝ) : 0 ≤ F y := by
    apply le_of_tendsto (ConditionalRead.cdf_bot ρ a)
    exact (eventually_le_atBot y).mono fun z hz => F.mono hz
  have hhi (y : ℝ) : F y ≤ 1 := by
    apply ge_of_tendsto (ConditionalRead.cdf_top ρ a)
    exact (eventually_ge_atTop y).mono fun z hz => F.mono hz
  have hl : 0 ≤ leftLim F x := (hlo (x-1)).trans (F.mono.le_leftLim (by linarith))
  obtain ⟨q,hq0,hq1⟩ := exists_rat_btwn hg
  have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_lt hq0,hq1.trans_le (hhi x)⟩
  let v := ConditionalRead.quantile (ConditionalRead.cdf ρ) (a,(q : ℝ))
  have hv (y : ℝ) : v ≤ y ↔ (q : ℝ) ≤ F y :=
    ConditionalRead.quantile_le_iff _ a hq (ConditionalRead.cdf_top ρ a)
      (ConditionalRead.cdf_bot ρ a) y
  refine ⟨q,le_antisymm ((hv x).mpr hq1.le) ?_⟩
  by_contra! hlt
  have he : (q : ℝ) ≤ F v := (hv v).mp le_rfl
  exact (not_lt_of_ge (he.trans (F.mono.le_leftLim hlt))) hq0

theorem conditional_spare_diffuse_of_product_ac {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (P : Measure A) [IsFiniteMeasure P]
    (hρ : ρ ≪ P.prod ConditionalRead.uniformReal) :
    ∀ᵐ a ∂ρ.fst, NullSingletonClass (ConditionalRead.conditionalReal ρ a) := by
  let Q := ConditionalRead.quantile (ConditionalRead.cdf ρ)
  let G (z : A × ℝ) := (z.1,Q z)
  have hQ : Measurable Q := ConditionalRead.measurable_cdf_quantile ρ
  have hG : Measurable G := measurable_fst.prodMk hQ
  have h (r : ℚ) : ∀ᵐ a ∂ρ.fst,
      ConditionalRead.conditionalReal ρ a {Q (a,(r : ℝ))} = 0 := by
    let f (a : A) := Q (a,(r : ℝ))
    have hf : Measurable f := hQ.comp (measurable_id.prodMk measurable_const)
    let S := {z : A × ℝ | z.2 = f z.1}
    have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    have hS_fiber (a : A) : Prod.mk a ⁻¹' S = {f a} := by ext u; rfl
    have hRef : (P.prod ConditionalRead.uniformReal) S = 0 := by
      rw [Measure.prod_apply hS]
      simp [hS_fiber,ConditionalRead.uniformReal]
    have hNull : ρ S = 0 := hρ hRef
    have hG₀ : ((ρ.fst.prod ConditionalRead.uniformReal).map G) S = 0 := by
      rw [show (ρ.fst.prod ConditionalRead.uniformReal).map G = ρ from
        ConditionalRead.exact_real_replay ρ]
      exact hNull
    rw [Measure.map_apply hG hS,Measure.prod_apply (hG hS)] at hG₀
    have hEach (a : A) :
        ConditionalRead.uniformReal (Prod.mk a ⁻¹' (G ⁻¹' S)) =
          ConditionalRead.conditionalReal ρ a {f a} := by
      have hfun : Measurable (fun u : ℝ =>
          ConditionalRead.quantile (ConditionalRead.cdf ρ) (a,u)) :=
        hQ.comp measurable_prodMk_left
      rw [← ConditionalRead.uniformReal_map_quantile ρ a,
        Measure.map_apply hfun (measurableSet_singleton (f a))]
      rfl
    have hz := (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hG hS))).mp hG₀
    filter_upwards [hz] with a ha
    exact (hEach a).symm.trans ha
  filter_upwards [ae_all_iff.mpr h] with a ha
  constructor
  intro x
  by_contra! hx
  obtain ⟨q,hq⟩ := atom_hit_by_rational_quantile ρ a x hx
  exact hx (hq ▸ ha q)

theorem spare_uniformize_after_density_change {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (P : Measure A) [IsFiniteMeasure P]
    (hρ : ρ ≪ P.prod ConditionalRead.uniformReal) :
    ∃ H : A × ℝ → ℝ, Measurable H ∧
      ρ.map (fun z => (z.1,H z)) = ρ.fst.prod ConditionalRead.uniformReal :=
  ⟨fun z => ConditionalRead.cdf ρ z.1 z.2,ConditionalRead.measurable_joint_cdf ρ,
    ConditionalRead.joint_cdf_is_uniform_of_conditional_diffuse ρ
      (conditional_spare_diffuse_of_product_ac ρ P hρ)⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem restore_pair_after_product_density_change {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    [StandardBorelSpace (∀ i, X i)] [Nonempty (∀ i, X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ρ : Measure (∀ i, X i)) [IsFiniteMeasure ρ] (hρ : ρ ≪ Measure.infinitePi μ)
    {S : (∀ i, X i) → (∀ i, X i)} {U : (∀ i, X i) → ℝ}
    (hS : Measurable S) (hU : Measurable U)
    (hLaw : (Measure.infinitePi μ).map (fun x => (S x,U x)) =
      (Measure.infinitePi μ).prod ConditionalRead.uniformReal) :
    ∃ (S' : (∀ i, X i) → (∀ i, X i)) (U' : (∀ i, X i) → ℝ),
      Measurable S' ∧ Measurable U' ∧
      ρ.map (fun x => (S' x,U' x)) = ρ.prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂ρ, ∃ n : ℕ, ∀ i ≥ n, S x i = S' x i) := by
  let A := (i : ℕ) → X i
  let P := Measure.infinitePi μ
  let m := ConditionalRead.uniformReal
  let J (x : A) := (S x,U x)
  have hJ : Measurable J := hS.prodMk hU
  let ζ := ρ.map J
  have hζ : ζ ≪ P.prod m := by
    change ρ.map J ≪ P.prod m
    change P.map J = P.prod m at hLaw
    rw [← hLaw]
    refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
    rw [Measure.map_apply hJ hs] at hz ⊢
    exact hρ hz
  let η := ζ.fst
  have hη : η ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
    change ζ.map Prod.fst s = 0
    rw [Measure.map_apply measurable_fst hs]
    apply hζ
    rw [← Measure.map_apply measurable_fst hs,Measure.map_fst_prod]
    simp [hz,m]
  have hMass : η univ = ρ univ := by
    change (ρ.map J).map Prod.fst univ = ρ univ
    rw [Measure.map_map measurable_fst hJ,Measure.map_apply (measurable_fst.comp hJ)
      MeasurableSet.univ,preimage_univ]
  obtain ⟨F,hF,hFmap⟩ := spare_uniformize_after_density_change ζ P hζ
  obtain ⟨T,hT,hTmap,hTail⟩ := sample_eventually_equal_of_product_ac μ η ρ hη hρ hMass
  obtain ⟨K,hK,hKmap⟩ := ConditionalRead.exists_uniform_sample (m.prod m)
  let Z (x : A) := (S x,F (J x))
  have hZ : Measurable Z := hS.prodMk (hF.comp hJ)
  have hZMap : ρ.map Z = η.prod m := by
    change ρ.map ((fun z : A × ℝ => (z.1,F z)) ∘ J) = _
    rw [← Measure.map_map (measurable_fst.prodMk hF) hJ]
    exact hFmap
  let D (z : A × ℝ) := ((z.1,(K z.2).1),(K z.2).2)
  have hD : Measurable D := by fun_prop
  have hDMap : (η.prod m).map D = (η.prod m).prod m := by
    change (η.prod m).map (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id K) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hK),
      ← Measure.map_prod_map _ _ measurable_id hK,Measure.map_id,hKmap]
    have hAssoc : ((η.prod m).prod m).map MeasurableEquiv.prodAssoc = η.prod (m.prod m) :=
      Measure.prodAssoc_prod
    rw [← hAssoc,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    exact Measure.map_id
  have hTMap' : (η.prod m).map T = ρ := by
    change ((η.prod m).map (fun z => (z.1,T z))).map Prod.snd = ρ at hTmap
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk hT)] at hTmap
    exact hTmap
  let S' (x : A) := T (D (Z x)).1
  let U' (x : A) := (D (Z x)).2
  have hS' : Measurable S' := hT.comp (hD.comp hZ).fst
  have hU' : Measurable U' := (hD.comp hZ).snd
  have hDZ : ρ.map (D ∘ Z) = (η.prod m).prod m := by
    rw [← Measure.map_map hD hZ,hZMap,hDMap]
  refine ⟨S',U',hS',hU',?_,?_⟩
  · change ρ.map (Prod.map T id ∘ D ∘ Z) = _
    rw [← Measure.map_map (hT.prodMap measurable_id) (hD.comp hZ),hDZ,
      ← Measure.map_prod_map _ _ hT measurable_id,hTMap',Measure.map_id]
  · have hTD : ∀ᵐ p ∂(η.prod m).prod m, ∃ n : ℕ, ∀ i ≥ n, p.1.1 i = T p.1 i := by
      refine ae_of_ae_map
        (p := fun p => ∃ n : ℕ, ∀ i ≥ n, p.1 i = T p i) measurable_fst.aemeasurable ?_
      rw [Measure.map_fst_prod]
      simpa [m] using hTail
    refine ae_of_ae_map
      (p := fun p => ∃ n : ℕ, ∀ i ≥ n, p.1.1 i = T p.1 i) (hD.comp hZ).aemeasurable ?_
    rwa [hDZ]

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal symmDiff
open Filter Function MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem le_of_setRing {A : Type*} [MeasurableSpace A]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : Set (Set A)} (hC : IsSetRing C) (hU : Set.univ ∈ C)
    (hGen : (inferInstance : MeasurableSpace A) = MeasurableSpace.generateFrom C)
    (hle : ∀ t ∈ C, μ t ≤ ν t) : μ ≤ ν := by
  apply Measure.le_iff.2
  intro s hs
  have hApprox (n : Nat) : μ s ≤ ν s + (2⁻¹ : ℝ≥0∞)^n := by
    have hh : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞)^n :=
      pos_iff_ne_zero.2 (pow_ne_zero n (ne_of_gt (ENNReal.inv_pos.2
        (show (2 : ℝ≥0∞) ≠ ∞ by simp))))
    obtain ⟨t,ht,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ+ν) hC ⟨{univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hU,by simp⟩
        hGen hs hh
    have hm : μ s ≤ μ t + μ (s\t) :=
      (measure_le_inter_add_sdiff μ s t).trans (add_le_add (measure_mono inter_subset_right) le_rfl)
    have hn : ν t ≤ ν s + ν (t\s) :=
      (measure_le_inter_add_sdiff ν t s).trans (add_le_add (measure_mono inter_subset_right) le_rfl)
    have hmSub : s\t ⊆ t ∆ s := by rw [Set.symmDiff_def]; exact subset_union_right
    have hnSub : t\s ⊆ t ∆ s := by rw [Set.symmDiff_def]; exact subset_union_left
    calc
      μ s ≤ μ t + μ (s\t) := hm
      _ ≤ ν t + μ (s\t) := add_le_add (hle t ht) le_rfl
      _ ≤ (ν s + ν (t\s)) + μ (s\t) := add_le_add hn le_rfl
      _ = ν s + (μ (s\t) + ν (t\s)) := by ac_rfl
      _ ≤ ν s + (μ+ν) (t ∆ s) := by
        rw [Measure.add_apply]
        exact add_le_add le_rfl (add_le_add (measure_mono hmSub) (measure_mono hnSub))
      _ ≤ _ := add_le_add le_rfl hd.le
  have hlim : Tendsto (fun n : Nat => ν s + (2⁻¹ : ℝ≥0∞)^n) atTop (nhds (ν s)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hApprox

theorem infinitePi_le_of_finite_heads {I : Type*} {A : I → Type*}
    [∀ i, MeasurableSpace (A i)]
    (μ ν : (i : I) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (c : ℝ≥0∞) (hc : c ≠ ∞)
    (h : ∀ u : Finset I, (Measure.pi (fun i : u => μ i)) ≤
      c • Measure.pi (fun i : u => ν i)) :
    Measure.infinitePi μ ≤ c • Measure.infinitePi ν := by
  have : IsFiniteMeasure (c • Measure.infinitePi ν) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact hc.lt_top
  apply le_of_setRing _ _ isSetRing_measurableCylinders (univ_mem_measurableCylinders A)
    generateFrom_measurableCylinders.symm
  intro t ht
  rcases (mem_measurableCylinders t).1 ht with ⟨u,T,hT,rfl⟩
  change Measure.infinitePi μ (u.restrict ⁻¹' T) ≤ (c • Measure.infinitePi ν) (u.restrict ⁻¹' T)
  have hu : Measurable (u.restrict : (∀ i, A i) → (i : u) → A i) :=
    Measurable.of_eval (fun i => measurable_pi_apply (i : I))
  have eμ : Measure.infinitePi μ (u.restrict ⁻¹' T) = (Measure.pi (fun i : u => μ i)) T := by
    rw [← Measure.map_apply hu hT,Measure.infinitePi_map_restrict]
  have eν : Measure.infinitePi ν (u.restrict ⁻¹' T) = (Measure.pi (fun i : u => ν i)) T := by
    rw [← Measure.map_apply hu hT,Measure.infinitePi_map_restrict]
  rw [Measure.smul_apply,eμ,eν]
  exact (Measure.le_iff.1 (h u)) T hT

theorem countable_measure_le_iff_singleton {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ ν : Measure A) :
    μ ≤ ν ↔ ∀ a, μ {a} ≤ ν {a} := by
  refine ⟨fun h a => h {a},?_⟩
  intro h
  apply Measure.le_iff.2
  intro S hS
  rw [← Measure.tsum_indicator_apply_singleton μ S hS,
    ← Measure.tsum_indicator_apply_singleton ν S hS]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases ha : a ∈ S
  · simpa only [Set.indicator_of_mem ha] using h a
  · simp [ha]

theorem infinitePi_le_of_letter_caps {I : Type*} {A : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [∀ i, Countable (A i)]
    (μ ν : (i : I) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (c : I → ℝ≥0∞)
    (M : ℝ≥0∞) (hM : M ≠ ∞) (hprod : ∀ u : Finset I, (∏ i ∈ u, c i) ≤ M)
    (h : ∀ i x, μ i {x} ≤ c i * ν i {x}) :
    Measure.infinitePi μ ≤ M • Measure.infinitePi ν := by
  apply infinitePi_le_of_finite_heads μ ν M hM
  intro u
  apply (countable_measure_le_iff_singleton _ _).2
  intro w
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_singleton,Measure.pi_singleton]
  refine (Finset.prod_le_prod (fun i _ => h i.1 (w i))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_coe_sort]
  gcongr
  exact hprod u

theorem infinitePi_le_of_summable_relative_bias {I : Type*} {A : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [∀ i, Countable (A i)]
    (μ ν : (i : I) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (ε : I → ℝ) (hh : ∀ i, 0 ≤ ε i) (hs : Summable ε)
    (h : ∀ i x, μ i {x} ≤ ENNReal.ofReal (1 + ε i) * ν i {x}) :
    Measure.infinitePi μ ≤ ENNReal.ofReal (Real.exp (∑' i, ε i)) • Measure.infinitePi ν := by
  refine infinitePi_le_of_letter_caps μ ν (fun i => ENNReal.ofReal (1 + ε i)) _
    ENNReal.ofReal_ne_top ?_ h
  intro u
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => add_nonneg zero_le_one (hh i))]
  apply ENNReal.ofReal_le_ofReal
  calc
    (∏ i ∈ u, (1 + ε i)) ≤ ∏ i ∈ u, Real.exp (ε i) := by
      apply Finset.prod_le_prod₀
      · exact fun i _ => add_nonneg zero_le_one (hh i)
      · exact fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (ε i)
    _ = Real.exp (∑ i ∈ u, ε i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' i, ε i) := Real.exp_le_exp.2 (hs.sum_le_tsum _ (fun i _ => hh i))

theorem geometric_bias_absolute_continuity (μ : Nat → Measure Bool) (ν : Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν]
    (h : ∀ i (b : Bool), μ i {b} ≤ ENNReal.ofReal (1 + ((1/2 : ℝ)^(i+2))) * ν {b}) :
    Measure.infinitePi μ ≪ Measure.infinitePi (fun _ : Nat => ν) := by
  apply Measure.absolutelyContinuous_of_le_smul
  apply infinitePi_le_of_summable_relative_bias μ (fun _ => ν) (fun i => (1/2 : ℝ)^(i+2))
    (fun _ => by positivity) _ h
  simpa only [pow_add] using summable_geometric_two.mul_right ((1/2 : ℝ)^2)

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem measurable_infinite_word_law {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (P : (i : I) → Bool → Measure (X i))
    [∀ i b, IsProbabilityMeasure (P i b)] :
    Measurable (fun a : I → Bool => Measure.infinitePi (fun i => P i (a i))) := by
  apply Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
    isSetRing_measurableCylinders.isSetSemiring.isPiSystem
  · intro T hT
    rcases (mem_measurableCylinders T).1 hT with ⟨F,S,hS,rfl⟩
    let k (b : F → Bool) := (Measure.pi (fun i : F => P i (b i))) S
    have e : (fun a : I → Bool => (Measure.infinitePi (fun i => P i (a i))) (cylinder F S)) =
        k ∘ F.restrict := by
      funext a
      change Measure.infinitePi (fun i => P i (a i)) (F.restrict ⁻¹' S) = _
      have hh : Measurable (F.restrict : (∀ i, X i) → (i : F) → X i) :=
        Measurable.of_eval fun i : F => measurable_pi_apply (i : I)
      rw [← Measure.map_apply hh hS,Measure.infinitePi_map_restrict]
      rfl
    rw [e]
    exact (measurable_of_countable k).comp (Measurable.of_eval fun i : F => measurable_pi_apply (i : I))
  · simpa only [measure_univ] using (measurable_const : Measurable (fun _ : I → Bool => (1 : ℝ≥0∞)))

theorem independent_word_mixture {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (D : I → Measure Bool) [∀ i, IsProbabilityMeasure (D i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)] :
    (Measure.infinitePi D).bind (fun a => Measure.infinitePi (fun i => P i (a i))) =
      Measure.infinitePi (fun i => (D i).bind (P i)) := by
  let H (a : I → Bool) := Measure.infinitePi (fun i => P i (a i))
  let M (i : I) := (D i).bind (P i)
  have hM (i : I) : IsProbabilityMeasure (M i) := isProbabilityMeasure_bind
    (measurable_of_countable (P i)).aemeasurable (ae_of_all _ fun _ => inferInstance)
  change (Measure.infinitePi D).bind H = Measure.infinitePi M
  refine (Measure.isProjectiveLimit_infinitePi M).unique ?_ |>.symm
  intro F
  let Hf (a : F → Bool) := Measure.pi (fun i : F => P i (a i))
  have hH : Measurable H := measurable_infinite_word_law P
  have hHf : Measurable Hf := measurable_of_countable _
  have hf : Measurable (F.restrict : (∀ i, X i) → (i : F) → X i) :=
    Measurable.of_eval fun i : F => measurable_pi_apply (i : I)
  have hf' : Measurable (F.restrict : (I → Bool) → F → Bool) :=
    Measurable.of_eval fun i : F => measurable_pi_apply (i : I)
  have e : (fun a => (H a).map F.restrict) = (fun a => Hf (F.restrict a)) := by
    funext a
    exact Measure.infinitePi_map_restrict (fun i => P i (a i))
  rw [Measure.map_bind hH.aemeasurable hf.aemeasurable,e,
    ← Measure.bind_map hf'.aemeasurable hHf.aemeasurable,Measure.infinitePi_map_restrict]
  change (Measure.pi (fun i : F => D i)).bind (fun a : F → Bool => Measure.pi (fun i : F => P i (a i))) = _
  rw [← Measure.infinitePi_eq_pi (fun i : F => D i)]
  have hh : (fun a : F → Bool => Measure.pi (fun i : F => P i (a i))) =
      (fun a : F → Bool => Measure.infinitePi (fun i : F => P i (a i))) := by
    funext a
    exact (Measure.infinitePi_eq_pi _).symm
  rw [hh,finite_independent_word_mixture,Measure.infinitePi_eq_pi]

theorem bind_mono_same_word_laws {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} {H : A → Measure B} (hH : Measurable H)
    (h : μ ≤ ν) : μ.bind H ≤ ν.bind H := by
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.bind_apply hS hH.aemeasurable,Measure.bind_apply hS hH.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem infinite_physical_reference_cap {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (D E : I → Measure Bool)
    [∀ i, IsProbabilityMeasure (D i)] [∀ i, IsProbabilityMeasure (E i)]
    (P : (i : I) → Bool → Measure (X i)) [∀ i b, IsProbabilityMeasure (P i b)]
    {c : ℝ≥0∞} (h : Measure.infinitePi D ≤ c • Measure.infinitePi E) :
    Measure.infinitePi (fun i => (D i).bind (P i)) ≤
      c • Measure.infinitePi (fun i => (E i).bind (P i)) := by
  let H (a : I → Bool) := Measure.infinitePi (fun i => P i (a i))
  have hH : Measurable H := measurable_infinite_word_law P
  rw [← independent_word_mixture D P,← independent_word_mixture E P]
  change (Measure.infinitePi D).bind H ≤ c • (Measure.infinitePi E).bind H
  rw [← Measure.bind_smul _ _ hH.aemeasurable]
  exact bind_mono_same_word_laws hH h

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1000000 in
theorem forward_pair_from_nearly_fair_physical_readings {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (R : (i : ℕ) → Set (X i × X i)) (hR : ∀ i, MeasurableSet (R i))
    (hRef : ∀ i x, (x,x) ∈ R i)
    (B : (i : ℕ) → OrderedBinaryReading (μ i) (R i))
    (hCap : ∀ j (b : Bool), (B j).digits {b} ≤
        ENNReal.ofReal (1 + ((1/2 : ℝ)^(j+2))) * fairDigit {b}) :
    ∃ (S : (∀ i, X i) → (∀ i, X i)) (U : (∀ i, X i) → ℝ),
      Measurable S ∧ Measurable U ∧
      (Measure.infinitePi μ).map (fun x => (S x,U x)) =
        (Measure.infinitePi μ).prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂Measure.infinitePi μ, ∀ᶠ i in atTop, (x i,S x i) ∈ R i) := by
  let P (i : ℕ) := (B i).law
  let D (i : ℕ) := (B i).digits
  let ν (i : ℕ) := fairDigit.bind (P i)
  let original := Measure.infinitePi μ
  let reference := Measure.infinitePi ν
  have hP (i : ℕ) (b : Bool) : IsProbabilityMeasure (P i b) := (B i).law_probability b
  have hD (i : ℕ) : IsProbabilityMeasure (D i) := (B i).digits_probability
  have hν (i : ℕ) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasure_bind (measurable_of_countable (P i)).aemeasurable (ae_of_all _ (hP i))
  let ε (i : ℕ) := (1/2 : ℝ)^(i+2)
  have hε : Summable ε := by
    simpa only [ε,pow_add] using summable_geometric_two.mul_right ((1/2 : ℝ)^2)
  have hDom := infinitePi_le_of_summable_relative_bias D (fun _ => fairDigit) ε
    (fun i => by positivity) hε hCap
  have hPhys := infinite_physical_reference_cap D (fun _ => fairDigit) P hDom
  have hMix : (fun i => (D i).bind (P i)) = μ := funext fun i => (B i).law_mixture
  rw [hMix] at hPhys
  have hAC : original ≪ reference := Measure.absolutelyContinuous_of_le_smul hPhys
  obtain ⟨s,u,hs,hu,hMap,hOrder⟩ := fair_reference_of_ordered_binary_sequence μ R hR hRef B
  have hn : Nonempty (∀ i, X i) := inferInstance
  obtain ⟨S,U,hS,hU,hSMap,hTail⟩ :=
    restore_pair_after_product_density_change ν original hAC hs hu hMap
  refine ⟨S,U,hS,hU,hSMap,?_⟩
  have hO : ∀ᵐ x ∂original, ∀ᶠ i in atTop, (x i,s x i) ∈ R i := hOrder.filter_mono hAC.ae_le
  filter_upwards [hO,hTail] with x hx htail
  obtain ⟨n,hn⟩ := htail
  filter_upwards [hx,eventually_ge_atTop n] with i hi hi'
  rwa [← hn i hi']

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem product_point_of_summable_deficits {A : Nat → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : (i : Nat) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (x : ∀ i, A i) (hpos : ∀ i, μ i {x i} ≠ 0)
    (hfin : (∑' i, (1 - μ i {x i})) ≠ ∞) :
    (Measure.infinitePi μ) {x} ≠ 0 := by
  let P := Measure.infinitePi μ
  let w (i : Nat) := μ i {x i}
  have h01 : ∀ i, w i ≤ 1 := fun _ => prob_le_one
  have ε : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.2 (show (2 : ℝ≥0∞) ≠ ∞ by simp)
  have hT : Tendsto (fun F : Finset Nat => ∑' i : {i // i ∉ F}, (1 - w i)) atTop (nhds 0) :=
    ENNReal.tendsto_tsum_compl_atTop_zero hfin
  obtain ⟨F,hF⟩ := (hT.eventually (gt_mem_nhds ε)).exists
  let B : Set (∀ i, A i) := ⋃ i : {i // i ∉ F}, (fun y => y i.1) ⁻¹' {x i.1}ᶜ
  have hB : MeasurableSet B := MeasurableSet.iUnion fun i =>
    (measurable_pi_apply i.1) (measurableSet_singleton _).compl
  have hBc : P B ≤ ∑' i : {i // i ∉ F}, (1 - w i) := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => ?_)
    have he : P ((fun y => y i.1) ⁻¹' ({x i.1} : Set (A i.1))ᶜ) =
        μ i.1 ({x i.1} : Set (A i.1))ᶜ := by
      rw [← Measure.map_apply (measurable_pi_apply i.1) (measurableSet_singleton _).compl,
        Measure.infinitePi_map_eval]
    rw [he,prob_compl_eq_one_sub (measurableSet_singleton _)]
  have hTail : (2⁻¹ : ℝ≥0∞) ≤ P Bᶜ := by
    rw [prob_compl_eq_one_sub hB,← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (hBc.trans hF.le) _
  have hFiniteTail (S : Finset Nat) : (2⁻¹ : ℝ≥0∞) ≤ ∏ i ∈ S \ F, w i := by
    have hSub : Bᶜ ⊆ ((↑(S\F) : Set Nat).pi (fun i => {x i})) := by
      intro y hy i hi
      have hi' : i ∉ F := (Finset.mem_sdiff.1 hi).2
      by_contra he
      exact hy (Set.mem_iUnion.2 ⟨⟨i,hi'⟩,he⟩)
    refine hTail.trans ((measure_mono (μ := P) hSub).trans_eq ?_)
    exact Measure.infinitePi_pi μ (fun i _ => measurableSet_singleton (x i))
  have hHead (S : Finset Nat) : (∏ i ∈ F, w i) ≤ ∏ i ∈ S∩F, w i :=
    Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right (fun i _ _ => h01 i)
  have hProd (S : Finset Nat) :
      (2⁻¹ : ℝ≥0∞) * (∏ i ∈ F, w i) ≤ ∏ i ∈ S, w i := by
    have e : S \ (S ∩ F) = S \ F := by
      ext i; by_cases hi : i ∈ S <;> simp [hi]
    rw [← Finset.prod_sdiff (f := w) (Finset.inter_subset_left : S∩F ⊆ S),e]
    calc
      _ ≤ (∏ i ∈ S \ F, w i) * (∏ i ∈ F, w i) :=
        mul_le_mul_of_nonneg_right (hFiniteTail S) bot_le
      _ ≤ _ := mul_le_mul_of_nonneg_left (hHead S) bot_le
  change (Measure.infinitePi μ) {x} ≠ 0
  rw [Measure.infinitePi_singleton,ENNReal.tprod_eq_iInf_prod h01]
  have hp : (2⁻¹ : ℝ≥0∞) * (∏ i ∈ F, w i) ≠ 0 :=
    mul_ne_zero ε.ne' (Finset.prod_ne_zero_iff.2 fun i _ => hpos i)
  exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hp) (le_iInf hProd)).ne'

theorem atomless_product_deficit_diverges {A : Nat → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : (i : Nat) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)] (x : ∀ i, A i)
    (hx : ∀ i, μ i {x i} ≠ 0) :
    (∑' i, (1 - μ i {x i})) = ∞ := by
  by_contra h
  exact (product_point_of_summable_deficits μ x hx h) (measure_singleton x)

theorem largest_point_mass {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : Measure A) [IsProbabilityMeasure μ] (h : ∃ a, μ {a} ≠ 0) :
    ∃ a, μ {a} ≠ 0 ∧ ∀ b, μ {b} ≤ μ {a} := by
  obtain ⟨a,ha⟩ := h
  let δ := μ {a}
  let S := {b | δ ≤ μ {b}}
  have hδ₀ : δ ≠ 0 := ha
  have hδt : δ ≠ ∞ := measure_ne_top _ _
  have hfin : S.Finite := by
    by_contra hi
    have hi' : S.Infinite := hi
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 hδ₀)
    obtain ⟨F,hFS,hcard⟩ := hi'.exists_subset_card_eq n
    have hn' : (1 : ℝ≥0∞) / δ < n := by simpa only [one_div] using hn
    have hLt : (1 : ℝ≥0∞) < (n : ℝ≥0∞) * δ := by
      apply lt_of_not_ge
      intro hc
      exact (not_le_of_gt hn') ((ENNReal.le_div_iff_mul_le (.inl hδ₀) (.inl hδt)).2 hc)
    have hSum : (n : ℝ≥0∞) * δ ≤ μ F := by
      rw [← sum_measure_singleton]
      have hD : (∑ b ∈ F, δ) = (n : ℝ≥0∞) * δ := by
        rw [Finset.sum_const,hcard,nsmul_eq_mul]
      rw [← hD]
      exact Finset.sum_le_sum (fun b hb => hFS hb)
    exact (not_lt_of_ge (hSum.trans prob_le_one)) hLt
  have haS : a ∈ S := by change δ ≤ μ {a}; exact le_rfl
  have hN : hfin.toFinset.Nonempty := ⟨a,(Set.Finite.mem_toFinset hfin).2 haS⟩
  obtain ⟨b,hb,hMax⟩ := Finset.exists_max_image hfin.toFinset (fun z => μ {z}) hN
  have hb' : δ ≤ μ {b} := ((Set.Finite.mem_toFinset hfin).1 hb : b ∈ S)
  refine ⟨b,(lt_of_lt_of_le (pos_iff_ne_zero.2 hδ₀) hb').ne',fun y => ?_⟩
  by_cases hy : y ∈ S
  · exact hMax y ((Set.Finite.mem_toFinset hfin).2 hy)
  · exact (le_of_lt (lt_of_not_ge hy)).trans hb'

theorem atomless_product_has_divergent_largest_atom_deficits {A : Nat → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : (i : Nat) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)] (h : ∀ i, ∃ a, μ i {a} ≠ 0) :
    ∃ x : ∀ i, A i, (∀ i y, μ i {y} ≤ μ i {x i}) ∧
      (∑' i, (1 - μ i {x i})) = ∞ := by
  choose x hx using fun i => largest_point_mass (μ i) (h i)
  exact ⟨x,fun i => (hx i).2,atomless_product_deficit_diverges μ x (fun i => (hx i).1)⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal ProbabilityTheory Topology
open Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

theorem real_median_strict_tails (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ c : ℝ, μ (Iio c) ≤ 2⁻¹ ∧ μ (Ioi c) ≤ 2⁻¹ := by
  let ρ : Measure (Unit × ℝ) := (Measure.dirac ()).prod μ
  have hfst : ρ.fst = Measure.dirac () := Measure.fst_prod
  have hμ : ConditionalRead.conditionalReal ρ () = μ := by
    ext T hT
    have h := ConditionalRead.conditionalReal_rect ρ (s := univ) MeasurableSet.univ hT
    rw [Measure.restrict_univ,hfst,lintegral_dirac,show ρ = (Measure.dirac ()).prod μ from rfl,
      Measure.prod_prod,measure_univ,one_mul] at h
    exact h
  let F := ConditionalRead.cdf ρ
  let c := ConditionalRead.quantile F ((),1/2)
  have hx (z : ℝ) : c ≤ z ↔ (1/2 : ℝ) ≤ F () z :=
    ConditionalRead.quantile_le_iff F () (by constructor <;> norm_num)
      (ConditionalRead.cdf_top ρ ()) (ConditionalRead.cdf_bot ρ ()) z
  have hne : NeBot (𝓝[<] c) := nhdsLT_neBot_of_exists_lt ⟨c-1,by linarith⟩
  have hLeft : leftLim (F ()) c ≤ (1/2 : ℝ) := by
    apply le_of_tendsto ((F ()).mono.tendsto_leftLim c)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (lt_of_not_ge (fun h => (not_le_of_gt hy) ((hx y).2 h))).le
  have hn : ENNReal.ofReal (1/2 : ℝ) = 2⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (show (0:ℝ)<2 by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,one_div]
  have hL : μ (Iio c) ≤ 2⁻¹ := by
    rw [← hμ,show ConditionalRead.conditionalReal ρ () = (F ()).measure from rfl,
      (F ()).measure_Iio (ConditionalRead.cdf_bot ρ ()),sub_zero,← hn]
    exact ENNReal.ofReal_le_ofReal hLeft
  have hU : 2⁻¹ ≤ μ (Iic c) := by
    rw [← hμ,show ConditionalRead.conditionalReal ρ () = (F ()).measure from rfl,
      (F ()).measure_Iic (ConditionalRead.cdf_bot ρ ()),sub_zero,← hn]
    exact ENNReal.ofReal_le_ofReal ((hx c).1 le_rfl)
  refine ⟨c,hL,?_⟩
  rw [← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left hU _

theorem ordered_median_cut_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ)
    (ha : ∀ z, μ {z} ≤ μ {a}) :
    ∃ C : Set ℝ, MeasurableSet C ∧
      (∀ x ∈ C, ∀ y ∉ C, x ≤ y) ∧
      (1-μ {a})/2 ≤ min (μ C) (μ Cᶜ) := by
  obtain ⟨m,hl,hr⟩ := real_median_strict_tails μ
  have K : ({m} : Set ℝ)ᶜ = Iio m ∪ Ioi m := by
    ext x
    change x ≠ m ↔ x < m ∨ m < x
    exact ne_iff_lt_or_gt
  have hd : Disjoint (Iio m) (Ioi m) :=
    Set.disjoint_left.2 fun _ hl hr => (lt_asymm hl hr)
  have hsum : 1-μ {m} = μ (Iio m)+μ (Ioi m) := by
    rw [← prob_compl_eq_one_sub (measurableSet_singleton m),K,measure_union hd measurableSet_Ioi]
  have hb : (1-μ {a})/2 ≤ max (μ (Iio m)) (μ (Ioi m)) := by
    apply ENNReal.div_le_of_le_mul
    rw [mul_two]
    calc
      1-μ {a} ≤ 1-μ {m} := tsub_le_tsub_left (ha m) _
      _ = _ := hsum
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
  by_cases h : μ (Ioi m) ≤ μ (Iio m)
  · refine ⟨Iio m,measurableSet_Iio,?_,?_⟩
    · exact fun x hx y hy => hx.le.trans (le_of_not_gt hy)
    · have hc : 2⁻¹ ≤ μ (Iio m)ᶜ := by
        rw [prob_compl_eq_one_sub measurableSet_Iio,← ENNReal.one_sub_inv_two]
        exact tsub_le_tsub_left hl _
      rwa [min_eq_left (hl.trans hc),← max_eq_left h]
  · refine ⟨Iic m,measurableSet_Iic,?_,?_⟩
    · exact fun x hx y hy => hx.trans (lt_of_not_ge hy).le
    · have hc : 2⁻¹ ≤ μ (Iic m) := by
        rw [← ENNReal.one_sub_inv_two,← compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi]
        exact tsub_le_tsub_left hr _
      rw [compl_Iic,min_eq_right (hr.trans hc),← max_eq_right (le_of_lt (lt_of_not_ge h))]
      exact hb

theorem ordered_cut_physical_coupling (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C : Set ℝ) (hC : MeasurableSet C) (hOrder : ∀ x ∈ C, ∀ y ∉ C, x ≤ y)
    (h0 : μ C ≠ 0) (h1 : μ Cᶜ ≠ 0) :
    ∃ Q : Measure (ℝ × ℝ), Q.map Prod.fst = μ[| C] ∧
      Q.map Prod.snd = μ[| Cᶜ] ∧ (∀ᵐ v ∂Q, v.1 ≤ v.2) := by
  have hq0 : IsProbabilityMeasure (μ[|C]) := cond_isProbabilityMeasure h0
  have hq1 : IsProbabilityMeasure (μ[|Cᶜ]) := cond_isProbabilityMeasure h1
  let Q := (μ[|C]).prod (μ[|Cᶜ])
  have hf : Q.map Prod.fst = μ[|C] := measurePreserving_fst.map_eq
  have hs : Q.map Prod.snd = μ[|Cᶜ] := measurePreserving_snd.map_eq
  refine ⟨Q,hf,hs,?_⟩
  have hL : ∀ᵐ z ∂Q, z.1 ∈ C := ae_of_ae_map measurable_fst.aemeasurable
    (by rw [hf]; exact ae_cond_mem hC)
  have hR : ∀ᵐ z ∂Q, z.2 ∈ Cᶜ := ae_of_ae_map measurable_snd.aemeasurable
    (by rw [hs]; exact ae_cond_mem hC.compl)
  filter_upwards [hL,hR] with z hz hw
  exact hOrder _ hz _ hw

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem divergent_oriented_median_readings (μ : Nat → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)]
    (hAtom : ∀ i, ∃ x, μ i {x} ≠ 0) :
    ∃ C : Nat → Set ℝ,
      (∀ i, MeasurableSet (C i)) ∧
      (∀ i, ∀ x ∈ C i, ∀ y ∉ C i, x ≤ y) ∧
      ∃ J : Set Nat, ∃ left : Bool,
        (∀ i ∈ J, min (μ i (C i)) (μ i (C i)ᶜ) ≠ 0) ∧
        (∀ i ∈ J, if left then μ i (C i) ≤ μ i (C i)ᶜ else μ i (C i)ᶜ ≤ μ i (C i)) ∧
        (∑' i, J.indicator (fun j => min (μ j (C j)) (μ j (C j)ᶜ)) i) = ∞ := by
  obtain ⟨a,hA,hSum⟩ := atomless_product_has_divergent_largest_atom_deficits μ hAtom
  choose C hC using fun i => ordered_median_cut_bound (μ i) (a i) (hA i)
  let p (i : Nat) := min (μ i (C i)) (μ i (C i)ᶜ)
  have hDiv : (∑' i, p i) = ∞ := by
    have h : (∑' i, (1-μ i {a i})/2) ≤ ∑' i, p i :=
      ENNReal.tsum_le_tsum fun i => (hC i).2.2
    rw [show (∑' i, (1 - μ i {a i}) / 2) = ∞ from by
      simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,hSum]
      exact ENNReal.top_mul (by simp)] at h
    exact top_unique h
  let J₀ := {i | p i ≠ 0 ∧ μ i (C i) ≤ μ i (C i)ᶜ}
  let J₁ := {i | p i ≠ 0 ∧ ¬μ i (C i) ≤ μ i (C i)ᶜ}
  have hPart : (fun i => J₀.indicator p i + J₁.indicator p i) = p := by
    funext i
    by_cases hp : p i = 0 <;> by_cases h : μ i (C i) ≤ μ i (C i)ᶜ <;>
      simp [J₀,J₁,hp,h,Set.indicator_apply]
  have hJoint : (∑' i, J₀.indicator p i) + (∑' i, J₁.indicator p i) = ∞ := by
    rw [← ENNReal.tsum_add,hPart,hDiv]
  refine ⟨C,fun i => (hC i).1,fun i => (hC i).2.1,?_⟩
  by_cases h : (∑' i, J₀.indicator p i) = ∞
  · exact ⟨J₀,true,fun _ hi => hi.1,fun _ hi => hi.2,h⟩
  · have h' : (∑' i, J₁.indicator p i) = ∞ := by
      by_contra hn
      exact ENNReal.add_ne_top.2 ⟨h,hn⟩ hJoint
    exact ⟨J₁,false,fun _ hi => hi.1,fun _ hi => le_of_lt (lt_of_not_ge hi.2),h'⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

abbrev realProductOrder : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}

theorem realProductOrder_measurable : MeasurableSet realProductOrder :=
  measurableSet_le measurable_fst measurable_snd

noncomputable def orientedMinorityMass {μ : Measure ℝ} {R : Set (ℝ × ℝ)}
    (B : OrderedBinaryReading μ R) (left : Bool) : ℝ :=
  if left then (μ B.lower).toReal else (μ B.lowerᶜ).toReal

set_option maxHeartbeats 850000 in
theorem nondegenerate_median_readout_bank (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [NullSingletonClass (Measure.infinitePi μ)]
    (hAtom : ∀ i, ∃ x, μ i {x} ≠ 0) :
    ∃ e : ℕ → ℕ, Injective e ∧ ∃ left : Bool,
      ∃ B : (i : ℕ) → OrderedBinaryReading (μ (e i)) realProductOrder,
        (∀ i, 0 < orientedMinorityMass (B i) left) ∧
        (∀ i, orientedMinorityMass (B i) left ≤ 1/2) ∧
        (∑' i, ENNReal.ofReal (orientedMinorityMass (B i) left)) = ∞ := by
  obtain ⟨C,hC,hOrd,J,left,hPos,hLeft,hSum⟩ := divergent_oriented_median_readings μ hAtom
  let p (i : ℕ) := min (μ i (C i)) (μ i (C i)ᶜ)
  have hSum' : (∑' j : J, p j.1) = ∞ := by
    rw [tsum_subtype]
    exact hSum
  have hJi : Infinite J := by
    by_contra! hJ
    have hJf : Finite J := hJ
    let D : Fintype J := Fintype.ofFinite J
    rw [tsum_fintype] at hSum'
    have hf : (∑ j : J, p j.1) ≠ ∞ := ENNReal.sum_ne_top.mpr
      (fun j _ => (lt_of_le_of_lt (min_le_left _ _) (measure_lt_top _ _)).ne)
    exact hf hSum'
  obtain ⟨f⟩ : Nonempty (ℕ ≃ J) := nonempty_equiv_of_countable
  let e (j : ℕ) := (f j).1
  have he : Injective e := Subtype.val_injective.comp f.injective
  have heJ (j : ℕ) : e j ∈ J := (f j).2
  have hNZL (j : ℕ) : μ (e j) (C (e j)) ≠ 0 := by
    intro hh
    exact hPos (e j) (heJ j) (by simp [hh])
  have hNZR (j : ℕ) : μ (e j) (C (e j))ᶜ ≠ 0 := by
    intro hh
    exact hPos (e j) (heJ j) (by simp [hh])
  have hQ (j : ℕ) := ordered_cut_physical_coupling (μ (e j)) (C (e j))
    (hC (e j)) (hOrd (e j)) (hNZL j) (hNZR j)
  choose Q hQ₁ hQ₂ hQO using hQ
  let B (j : ℕ) : OrderedBinaryReading (μ (e j)) realProductOrder :=
    ⟨C (e j),hC (e j),hNZL j,hNZR j,Q j,hQ₁ j,hQ₂ j,hQO j⟩
  have hCdf (j : ℕ) : orientedMinorityMass (B j) left = (p (e j)).toReal := by
    have hDir := hLeft (e j) (heJ j)
    cases left
    · change μ (e j) (C (e j))ᶜ ≤ μ (e j) (C (e j)) at hDir
      change (μ (e j) (C (e j))ᶜ).toReal = (min (μ (e j) (C (e j))) (μ (e j) (C (e j))ᶜ)).toReal
      rw [min_eq_right hDir]
    · change μ (e j) (C (e j)) ≤ μ (e j) (C (e j))ᶜ at hDir
      change (μ (e j) (C (e j))).toReal = (min (μ (e j) (C (e j))) (μ (e j) (C (e j))ᶜ)).toReal
      rw [min_eq_left hDir]
  have hTop (i : ℕ) : p i ≠ ∞ := (lt_of_le_of_lt (min_le_left _ _) (measure_lt_top _ _)).ne
  refine ⟨e,he,left,B,?_,?_,?_⟩
  · intro j
    rw [hCdf]
    exact ENNReal.toReal_pos (hPos (e j) (heJ j)) (hTop _)
  · intro j
    have hTotal : (μ (e j) (C (e j))).toReal + (μ (e j) (C (e j))ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have hOne : μ (e j) (C (e j)) + μ (e j) (C (e j))ᶜ = 1 := by
        rw [← measure_union disjoint_compl_right (hC (e j)).compl,
          union_compl_self,measure_univ]
      rw [hOne,ENNReal.toReal_one]
    have hA := ENNReal.toReal_mono (measure_ne_top (μ (e j)) (C (e j)))
      (show p (e j) ≤ μ (e j) (C (e j)) from min_le_left _ _)
    have hB := ENNReal.toReal_mono (measure_ne_top (μ (e j)) (C (e j))ᶜ)
      (show p (e j) ≤ μ (e j) (C (e j))ᶜ from min_le_right _ _)
    rw [hCdf]
    linarith
  · simp_rw [hCdf,ENNReal.ofReal_toReal (hTop _)]
    exact (f.tsum_eq (fun j : J => p j.1)).trans hSum'

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical BigOperators ENNReal
open Finset MeasureTheory

namespace InvariantsUniversality.Transport.ProductMonge

def majorityMass (p : Nat → ℝ) (start len : Nat) : ℝ :=
  ∏ i ∈ Finset.range len, (1-p (start+i))

theorem majorityMass_nonneg (p : Nat → ℝ) (h : ∀ i, p i ≤ 1) (s n : Nat) :
    0 ≤ majorityMass p s n :=
  Finset.prod_nonneg fun i _ => sub_nonneg.2 (h (s+i))

theorem majority_mass_upper (p : Nat → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (s n : Nat) :
    (1 + ∑ i ∈ Finset.range n, p (s+i)) * majorityMass p s n ≤ 1 := by
  induction n with
  | zero => simp [majorityMass]
  | succ n ih =>
    let U := ∑ i ∈ Finset.range n, p (s+i)
    let t := p (s+n)
    have hu : 0 ≤ U := Finset.sum_nonneg fun i _ => h0 (s+i)
    have ht : 0 ≤ t := h0 _
    have hp : 0 ≤ majorityMass p s n := majorityMass_nonneg p h1 s n
    have hc : (1+(U+t))*(1-t) ≤ 1+U := by
      nlinarith [mul_nonneg ht (add_nonneg hu ht)]
    rw [Finset.sum_range_succ,majorityMass,Finset.prod_range_succ]
    change (1+(U+t))*(majorityMass p s n*(1-t)) ≤ 1
    calc
      _ = ((1+(U+t))*(1-t))*majorityMass p s n := by ring
      _ ≤ (1+U)*majorityMass p s n := mul_le_mul_of_nonneg_right hc hp
      _ ≤ 1 := ih

theorem first_majority_crossing (p : Nat → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (s : Nat) (δ : ℝ) (hsmall : ∀ i, s ≤ i → p i ≤ δ)
    (hEnough : ∃ n, 1 < ∑ i ∈ Finset.range n, p (s+i)) :
    ∃ n, 0 < n ∧ 1/2-δ/2 ≤ majorityMass p s n ∧ majorityMass p s n ≤ 1/2 ∧
      ∀ m < n, 1/2 < majorityMass p s m := by
  have hEx : ∃ n, majorityMass p s n ≤ 1/2 := by
    obtain ⟨n,hn⟩ := hEnough
    have hcap := majority_mass_upper p h0 h1 s n
    have hm := majorityMass_nonneg p h1 s n
    have e : 2 * majorityMass p s n ≤
        (1+∑ i ∈ Finset.range n, p (s+i))*majorityMass p s n :=
      mul_le_mul_of_nonneg_right (by linarith) hm
    exact ⟨n,by linarith [e.trans hcap]⟩
  let n := Nat.find hEx
  have hN : majorityMass p s n ≤ 1/2 := Nat.find_spec hEx
  have hN₀ : n ≠ 0 := by
    intro hz
    rw [hz] at hN
    norm_num [majorityMass] at hN
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hN₀
  have hLess : m < n := hm.symm ▸ Nat.lt_succ_self _
  have hp : 1/2 < majorityMass p s m := lt_of_not_ge (Nat.find_min hEx hLess)
  have hq : p (s+m) ≤ δ := hsmall _ (Nat.le_add_right _ _)
  have hlow : 1/2-δ/2 ≤ majorityMass p s n := by
    rw [hm,majorityMass,Finset.prod_range_succ]
    change 1/2-δ/2 ≤ majorityMass p s m * (1-p (s+m))
    calc
      _ = (1/2)*(1-δ) := by ring
      _ ≤ (1/2)*(1-p (s+m)) := mul_le_mul_of_nonneg_left (sub_le_sub_left hq _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.2 (h1 _))
  exact ⟨n,Nat.pos_of_ne_zero hN₀,hlow,hN,
    fun m hm => lt_of_not_ge (Nat.find_min hEx hm)⟩

theorem fresh_nearly_fair_majority_blocks (p δ : Nat → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hsmall : ∀ k, ∃ n, ∀ i, n ≤ i → p i ≤ δ k)
    (hEnough : ∀ s, ∃ n, 1 < ∑ i ∈ Finset.range n, p (s+i)) :
    ∃ s len : Nat → Nat, (∀ k, 0 < len k) ∧ (∀ k, s k + len k ≤ s (k+1)) ∧
      (∀ k, 1/2-δ k/2 ≤ majorityMass p (s k) (len k) ∧
        majorityMass p (s k) (len k) ≤ 1/2) := by
  choose T hT using hsmall
  have hCross (N k : Nat) : ∃ n, 0 < n ∧
      1/2-δ k/2 ≤ majorityMass p (max N (T k)) n ∧
      majorityMass p (max N (T k)) n ≤ 1/2 ∧
      ∀ m < n, 1/2 < majorityMass p (max N (T k)) m :=
    first_majority_crossing p h0 h1 _ _
      (fun i hi => hT k i ((le_max_right N (T k)).trans hi)) (hEnough _)
  choose length hlength using hCross
  let next (N k : Nat) : Nat × Nat := (max N (T k),length N k)
  let B : Nat → Nat × Nat :=
    Nat.rec (next 0 0) (fun k prev => next (prev.1+prev.2) (k+1))
  refine ⟨fun k => (B k).1,fun k => (B k).2,?_,?_,?_⟩
  · intro k
    cases k with
    | zero => exact (hlength 0 0).1
    | succ k => exact (hlength ((B k).1+(B k).2) (k+1)).1
  · intro k
    exact le_max_left ((B k).1+(B k).2) (T (k+1))
  · intro k
    cases k with
    | zero => exact ⟨(hlength 0 0).2.1,(hlength 0 0).2.2.1⟩
    | succ k =>
      have h := hlength ((B k).1+(B k).2) (k+1)
      exact ⟨h.2.1,h.2.2.1⟩

theorem majorityMass_is_word_probability (p : Nat → ℝ) (s n : Nat)
    (ν : Nat → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (b : Bool) (hp : ∀ i, p i ≤ 1)
    (hν : ∀ i, ν i {b} = ENNReal.ofReal (1-p i)) :
    (Measure.pi (fun i : Fin n => ν (s+i))) {fun _ => b} =
      ENNReal.ofReal (majorityMass p s n) := by
  rw [Measure.pi_singleton,majorityMass,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.2 (hp (s+i)))]
  simp only [hν]
  exact Fin.prod_univ_eq_prod_range (fun i => ENNReal.ofReal (1-p (s+i))) n

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal BigOperators
open Finset Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem exists_rare_batch_sizes (ε : ℝ) (hε : 0 < ε) :
    ∃ N : Nat → Nat, ∀ k, 1 ≤ (N k : ℝ) * ε^(k+1) := by
  have h (k : Nat) : ∃ N : Nat, 1 ≤ (N : ℝ)*ε^(k+1) := by
    obtain ⟨N,hN⟩ := exists_nat_gt ((ε^(k+1))⁻¹)
    refine ⟨N,?_⟩
    have hpos : 0 < ε^(k+1) := pow_pos hε _
    exact le_of_lt (by
      have h := mul_lt_mul_of_pos_right hN hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at h)
  choose N hN using h
  exact ⟨N,hN⟩

def rareStageStart (N : Nat → Nat) (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, N j * (j+1)

theorem rareStageStart_succ (N : Nat → Nat) (k : Nat) :
    rareStageStart N (k+1) = rareStageStart N k + N k * (k+1) :=
  Finset.sum_range_succ _ _

theorem rareStageStart_mono (N : Nat → Nat) : Monotone (rareStageStart N) :=
  monotone_nat_of_le_succ fun k => rareStageStart_succ N k ▸ Nat.le_add_right _ _

def rareBlockStart (N : Nat → Nat) (a : Σ k : Nat, Fin (N k)) : Nat :=
  rareStageStart N a.1 + a.2.val*(a.1+1)

def rareBlockProb (N : Nat → Nat) (p : Nat → ℝ) (a : Σ k : Nat, Fin (N k)) : ℝ :=
  ∏ j ∈ Finset.range (a.1+1), p (rareBlockStart N a+j)

theorem rareBlock_disjoint (N : Nat → Nat) :
    Pairwise fun a b : Σ k : Nat, Fin (N k) =>
      Disjoint (Set.Ico (rareBlockStart N a) (rareBlockStart N a+(a.1+1)))
        (Set.Ico (rareBlockStart N b) (rareBlockStart N b+(b.1+1))) := by
  have hStage (a b : Σ k : Nat, Fin (N k)) (h : a.1 < b.1) :
      rareBlockStart N a+(a.1+1) ≤ rareBlockStart N b := by
    calc
      _ = rareStageStart N a.1 + (a.2.val+1)*(a.1+1) := by
        unfold rareBlockStart
        rw [Nat.add_mul,one_mul,Nat.add_assoc]
      _ ≤ rareStageStart N a.1 + (N a.1)*(a.1+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ a.2.isLt) _
      _ = rareStageStart N (a.1+1) := (rareStageStart_succ N a.1).symm
      _ ≤ rareStageStart N b.1 := rareStageStart_mono N h
      _ ≤ rareBlockStart N b := Nat.le_add_right _ _
  have hLocal (k : Nat) (i j : Fin (N k)) (h : i < j) :
      rareBlockStart N ⟨k,i⟩+(k+1) ≤ rareBlockStart N ⟨k,j⟩ := by
    change rareStageStart N k+i.val*(k+1)+(k+1) ≤ rareStageStart N k+j.val*(k+1)
    calc
      _ = rareStageStart N k + (i.val+1)*(k+1) := by rw [Nat.add_mul,one_mul,Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hinterval (l u l' u' : Nat) (h : u ≤ l') :
      Disjoint (Set.Ico l u) (Set.Ico l' u') :=
    Set.disjoint_left.2 fun _ hM hN => (not_lt_of_ge (h.trans hN.1)) hM.2
  rintro ⟨k,i⟩ ⟨l,j⟩ hne
  rcases lt_trichotomy k l with h|rfl|h
  · exact hinterval _ _ _ _ (hStage ⟨k,i⟩ ⟨l,j⟩ h)
  · have hneq : i ≠ j := fun h => hne (congrArg (Sigma.mk k) h)
    rcases lt_or_gt_of_ne hneq with h|h
    · exact hinterval _ _ _ _ (hLocal k i j h)
    · exact (hinterval _ _ _ _ (hLocal k j i h)).symm
  · exact (hinterval _ _ _ _ (hStage ⟨l,j⟩ ⟨k,i⟩ h)).symm

theorem rareBlock_prob_bounds (ε : ℝ) (p : Nat → ℝ) (N : Nat → Nat)
    (hε : 0 ≤ ε) (hl : ∀ i, ε ≤ p i) (hu : ∀ i, p i ≤ 1/2)
    (a : Σ k : Nat, Fin (N k)) :
    ε^(a.1+1) ≤ rareBlockProb N p a ∧ rareBlockProb N p a ≤ (1/2 : ℝ)^(a.1+1) := by
  unfold rareBlockProb
  constructor
  · simpa only [Finset.prod_const,Finset.card_range] using
      Finset.prod_le_prod₀ (s := Finset.range (a.1+1)) (f := fun _ => ε)
        (fun _ _ => hε) (fun j _ => hl (rareBlockStart N a+j))
  · simpa only [Finset.prod_const,Finset.card_range] using
      Finset.prod_le_prod₀ (s := Finset.range (a.1+1)) (g := fun _ => (1/2 : ℝ))
        (fun j _ => hε.trans (hl (rareBlockStart N a+j))) (fun j _ => hu (rareBlockStart N a+j))

theorem rareBlock_batch_mass (ε : ℝ) (p : Nat → ℝ) (N : Nat → Nat)
    (hε : 0 ≤ ε) (hl : ∀ i, ε ≤ p i) (hu : ∀ i, p i ≤ 1/2)
    (hN : ∀ k, 1 ≤ (N k : ℝ) * ε^(k+1)) (k : Nat) :
    1 ≤ ∑ j : Fin (N k), rareBlockProb N p ⟨k,j⟩ := by
  calc
    1 ≤ (N k : ℝ)*ε^(k+1) := hN k
    _ = ∑ _ : Fin (N k), ε^(k+1) := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => (rareBlock_prob_bounds ε p N hε hl hu ⟨k,j⟩).1

theorem rareBlock_batch_diverges (ε : ℝ) (p : Nat → ℝ) (N : Nat → Nat)
    (hε : 0 ≤ ε) (hl : ∀ i, ε ≤ p i) (hu : ∀ i, p i ≤ 1/2)
    (hN : ∀ k, 1 ≤ (N k : ℝ) * ε^(k+1)) :
    (∑' a : Σ k : Nat, Fin (N k), ENNReal.ofReal (rareBlockProb N p a)) = ∞ := by
  rw [ENNReal.tsum_sigma' (fun a => ENNReal.ofReal (rareBlockProb N p a))]
  have h (k : Nat) : (1 : ℝ≥0∞) ≤ ∑' j : Fin (N k), ENNReal.ofReal (rareBlockProb N p ⟨k,j⟩) := by
    rw [tsum_fintype,← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      (pow_nonneg hε _).trans (rareBlock_prob_bounds ε p N hε hl hu ⟨k,j⟩).1),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (rareBlock_batch_mass ε p N hε hl hu hN k)
  apply top_unique
  calc
    ∞ = ∑' _ : Nat, (1 : ℝ≥0∞) := by simp
    _ ≤ _ := ENNReal.tsum_le_tsum h

theorem rareBlock_vanishes_under_enumeration (ε : ℝ) (p : Nat → ℝ) (N : Nat → Nat)
    (hε : 0 ≤ ε) (hl : ∀ i, ε ≤ p i) (hu : ∀ i, p i ≤ 1/2)
    (e : Nat ≃ (Σ k : Nat, Fin (N k))) :
    Tendsto (fun n => rareBlockProb N p (e n)) atTop (nhds 0) := by
  have hstage : Tendsto (fun n => (e n).1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    let before : Finset (Σ j : Nat, Fin (N j)) := (Finset.range k).sigma (fun _ => Finset.univ)
    obtain ⟨M,hM⟩ := (before.finite_toSet.image e.symm).bddAbove
    refine eventually_atTop.2 ⟨M+1,fun n hn => ?_⟩
    by_contra! h
    have hmem : e n ∈ before := by simp [before,h]
    have hpre : n ∈ e.symm '' (before : Set (Σ j : Nat, Fin (N j))) :=
      ⟨e n,hmem,e.symm_apply_apply n⟩
    exact Nat.not_succ_le_self _ (hn.trans (hM hpre))
  have hp : Tendsto (fun n : Nat => (1/2 : ℝ)^(n+1)) atTop (nhds 0) := by
    have hh : Tendsto (fun n : Nat => (1/2 : ℝ)^n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [pow_succ,zero_mul] using hh.mul_const (1/2 : ℝ)
  exact squeeze_zero (fun n =>
    (pow_nonneg hε _).trans (rareBlock_prob_bounds ε p N hε hl hu (e n)).1)
    (fun n => (rareBlock_prob_bounds ε p N hε hl hu (e n)).2) (hp.comp hstage)

theorem nonvanishing_minority_regroup (ε : ℝ) (p : Nat → ℝ)
    (hε : 0 < ε) (hl : ∀ i, ε ≤ p i) (hu : ∀ i, p i ≤ 1/2) :
    ∃ s len : Nat → Nat, (∀ i, 0 < len i) ∧
      (Pairwise fun i j => Disjoint (Set.Ico (s i) (s i+len i)) (Set.Ico (s j) (s j+len j))) ∧
      Tendsto (fun j => ∏ k ∈ Finset.range (len j), p (s j+k)) atTop (nhds 0) ∧
      (∑' j, ENNReal.ofReal (∏ k ∈ Finset.range (len j), p (s j+k))) = ∞ := by
  obtain ⟨N,hN⟩ := exists_rare_batch_sizes ε hε
  have hNPos (k : Nat) : 0 < N k := by
    apply Nat.pos_of_ne_zero
    intro h
    have hM := hN k
    rw [h] at hM
    norm_num at hM
  let addr : Nat → (Σ k : Nat, Fin (N k)) := fun k => ⟨k,⟨0,hNPos k⟩⟩
  have : Infinite (Σ k : Nat, Fin (N k)) :=
    Infinite.of_injective addr (fun _ _ h => congrArg Sigma.fst h)
  obtain ⟨e⟩ : Nonempty (Nat ≃ (Σ k : Nat, Fin (N k))) := nonempty_equiv_of_countable
  refine ⟨fun j => rareBlockStart N (e j),fun j => (e j).1+1,?_,?_,?_,?_⟩
  · intro j; exact Nat.succ_pos _
  · intro i j h
    exact rareBlock_disjoint N (e.injective.ne h)
  · exact rareBlock_vanishes_under_enumeration ε p N hε.le hl hu e
  · change (∑' j, ENNReal.ofReal (rareBlockProb N p (e j))) = ∞
    rw [e.tsum_eq (fun a => ENNReal.ofReal (rareBlockProb N p a))]
    exact rareBlock_batch_diverges ε p N hε.le hl hu hN

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal Topology
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem divergent_nonnegative_tails_cross (p : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ p i)
    (hDiv : (∑' i, ENNReal.ofReal (p i)) = ∞) (s : ℕ) :
    ∃ n, 1 < ∑ i ∈ Finset.range n, p (s+i) := by
  by_contra! hn
  let c := (∑ i ∈ Finset.range s, p i) + 1
  have hb (n : ℕ) : (∑ i ∈ Finset.range n, p i) ≤ c := by
    by_cases h : n ≤ s
    · have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        (f := p) (fun i _ _ => h₀ i)
      exact hle.trans (le_add_of_nonneg_right zero_le_one)
    · have he : n = s + (n-s) := by omega
      rw [he,Finset.sum_range_add]
      exact add_le_add_right (hn _) _
  have H : (∑' i, ENNReal.ofReal (p i)) ≤ ENNReal.ofReal c := by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h₀ i)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  rw [hDiv] at H
  exact ENNReal.ofReal_ne_top (top_unique H)

theorem nonvanishing_nonnegative_subsequence (p : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ p i)
    (h : ¬ Tendsto p atTop (𝓝 0)) :
    ∃ ε > 0, ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ j, ε ≤ p (e j) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε,hε,h⟩ := h
  have h' (n : ℕ) : ∃ i, n ≤ i ∧ ε ≤ p i := by
    obtain ⟨i,hi,hni⟩ := h n
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (h₀ i)] at hni
    exact ⟨i,hi,hni⟩
  choose next hn hnext using h'
  let e : ℕ → ℕ := Nat.rec (next 0) (fun _ old => next (old+1))
  refine ⟨ε,hε,e,strictMono_nat_of_lt_succ (fun j => hn (e j+1)),?_⟩
  intro j
  cases j with
  | zero => exact hnext 0
  | succ j => exact hnext (e j+1)

theorem disjoint_slices_addresses {s len : ℕ → ℕ} {e : ℕ → ℕ} (he : Injective e)
    (h : Pairwise fun j k => Disjoint (Set.Ico (s j) (s j+len j)) (Set.Ico (s k) (s k+len k))) :
    Injective (fun q : (j : ℕ) × Fin (len j) => e (s q.1+q.2)) := by
  rintro ⟨j,u⟩ ⟨k,v⟩ hh
  have heq : s j + (u : ℕ) = s k + (v : ℕ) := he hh
  by_cases hj : j = k
  · subst k
    have huv : u = v := Fin.ext (by omega)
    subst v
    rfl
  · have hLeft : s j + (u : ℕ) ∈ Set.Ico (s j) (s j+len j) := ⟨by omega,by have := u.isLt; omega⟩
    have hRight : s k + (v : ℕ) ∈ Set.Ico (s k) (s k+len k) := ⟨by omega,by have := v.isLt; omega⟩
    exact (Set.disjoint_left.1 (h hj) hLeft (heq.symm ▸ hRight)).elim

theorem rare_minority_block_layout (p : ℕ → ℝ) (h₀ : ∀ i, 0 < p i)
    (h₁ : ∀ i, p i ≤ 1/2) (hDiv : (∑' i, ENNReal.ofReal (p i)) = ∞) :
    ∃ (len : ℕ → ℕ) (a : ((j : ℕ) × Fin (len j)) → ℕ),
      Injective a ∧ (∀ j, 0 < len j) ∧
        (∀ j, 0 < ∏ k : Fin (len j), p (a ⟨j,k⟩)) ∧
        (∀ j, (∏ k : Fin (len j), p (a ⟨j,k⟩)) ≤ 1/2) ∧
        Tendsto (fun j => ∏ k : Fin (len j), p (a ⟨j,k⟩)) atTop (𝓝 0) ∧
        (∑' j, ENNReal.ofReal (∏ k : Fin (len j), p (a ⟨j,k⟩))) = ∞ := by
  by_cases h : Tendsto p atTop (𝓝 0)
  · let a (q : (j : ℕ) × Fin 1) := q.1
    have ha : Injective a := by rintro ⟨j,u⟩ ⟨k,v⟩ rfl; congr; exact Subsingleton.elim _ _
    refine ⟨fun _ => 1,a,ha,fun _ => Nat.zero_lt_one,?_,?_,?_,?_⟩
    · intro j; simpa [a] using h₀ j
    · intro j; simpa [a] using h₁ j
    · simpa [a] using h
    · simpa [a] using hDiv
  · obtain ⟨ε,hε,e,he,hep⟩ := nonvanishing_nonnegative_subsequence p (fun i => (h₀ i).le) h
    obtain ⟨s,len,hlen,hds,hlim,hmass⟩ := nonvanishing_minority_regroup ε (p ∘ e) hε hep
      (fun _ => h₁ _)
    let a (q : (j : ℕ) × Fin (len j)) := e (s q.1+q.2)
    have hF (j : ℕ) : (∏ k : Fin (len j), p (a ⟨j,k⟩)) =
        ∏ k ∈ Finset.range (len j), p (e (s j+k)) :=
      Fin.prod_univ_eq_prod_range (fun k => p (e (s j+k))) (len j)
    refine ⟨len,a,disjoint_slices_addresses he.injective hds,hlen,?_,?_,?_,?_⟩
    · intro j
      exact Finset.prod_pos (fun _ _ => h₀ _)
    · intro j
      have hBound : (∏ k : Fin (len j), p (a ⟨j,k⟩)) ≤ (1/2 : ℝ)^len j := by
        calc
          _ ≤ ∏ _ : Fin (len j), (1/2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => (h₀ _).le) (fun _ _ => h₁ _)
          _ = _ := by simp
      refine hBound.trans ?_
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hlen j).ne'
      rw [hk,pow_succ]
      have hpow : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 1/2)
    · simp_rw [hF]
      exact hlim
    · simp_rw [hF]
      exact hmass

theorem near_fair_blocks_from_positive_minorities (p δ : ℕ → ℝ) (h₀ : ∀ i, 0 < p i)
    (h₁ : ∀ i, p i ≤ 1/2) (hDiv : (∑' i, ENNReal.ofReal (p i)) = ∞)
    (hδ : ∀ j, 0 < δ j) :
    ∃ (len₀ len₁ : ℕ → ℕ) (a : ((j : ℕ) × Fin (len₀ j)) → ℕ)
      (b : ((j : ℕ) × Fin (len₁ j)) → ℕ),
      Injective a ∧ Injective b ∧ (∀ j, 0 < len₀ j) ∧ (∀ j, 0 < len₁ j) ∧
      (∀ j, 0 < ∏ k : Fin (len₀ j), p (a ⟨j,k⟩)) ∧
      (∀ j, (∏ k : Fin (len₀ j), p (a ⟨j,k⟩)) ≤ 1/2) ∧
      (∀ j, let q (i : ℕ) := ∏ k : Fin (len₀ i), p (a ⟨i,k⟩)
            let r := ∏ k : Fin (len₁ j), (1-q (b ⟨j,k⟩))
            1/2-δ j/2 ≤ r ∧ r ≤ 1/2) := by
  obtain ⟨len₀,a,ha,hl₀,hPos,hBound,hlim,hmass⟩ := rare_minority_block_layout p h₀ h₁ hDiv
  let q (i : ℕ) := ∏ k : Fin (len₀ i), p (a ⟨i,k⟩)
  have hq₀ (j : ℕ) : 0 ≤ q j := (hPos j).le
  have hq₁ (j : ℕ) : q j ≤ 1 := (hBound j).trans (by norm_num)
  have hSmall (j : ℕ) : ∃ n, ∀ i, n ≤ i → q i ≤ δ j := by
    obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hlim (δ j) (hδ j)
    refine ⟨n,fun i hi => ?_⟩
    have h := hn i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hq₀ i)] at h
    exact h.le
  obtain ⟨s,len₁,hl₁,hstep,hfair⟩ := fresh_nearly_fair_majority_blocks q δ hq₀ hq₁ hSmall
    (divergent_nonnegative_tails_cross q hq₀ hmass)
  have hMono : Monotone s := monotone_nat_of_le_succ (fun j => (Nat.le_add_right _ _).trans (hstep j))
  have hDs : Pairwise (fun j k => Disjoint (Set.Ico (s j) (s j+len₁ j)) (Set.Ico (s k) (s k+len₁ k))) := by
    have hlt (j k : ℕ) (h : j < k) :
        Disjoint (Set.Ico (s j) (s j+len₁ j)) (Set.Ico (s k) (s k+len₁ k)) := by
      have hh : s j+len₁ j ≤ s k := (hstep j).trans (hMono h)
      exact Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge (hh.trans hy.1)) hx.2
    intro j k hj
    rcases lt_or_gt_of_ne hj with hj|hj
    · exact hlt _ _ hj
    · exact (hlt _ _ hj).symm
  let b (v : (j : ℕ) × Fin (len₁ j)) := s v.1+v.2
  refine ⟨len₀,len₁,a,b,ha,disjoint_slices_addresses injective_id hDs,hl₀,hl₁,hPos,hBound,?_⟩
  intro j
  change 1/2-δ j/2 ≤ (∏ k : Fin (len₁ j), (1-q (s j+k))) ∧
    (∏ k : Fin (len₁ j), (1-q (s j+k))) ≤ 1/2
  rw [Fin.prod_univ_eq_prod_range (fun k => 1-q (s j+k))]
  exact hfair j

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

def groupedLower {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} {R : (i : I) → Set (X i × X i)}
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (low : Bool) :
    Set ((i : I) → X i) :=
  if low then Set.univ.pi (fun i => (B i).lower)
  else (Set.univ.pi (fun i => (B i).lowerᶜ))ᶜ

theorem groupedLower_measurable {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} {R : (i : I) → Set (X i × X i)}
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (low : Bool) :
    MeasurableSet (groupedLower B low) := by
  cases low
  · change MeasurableSet (Set.univ.pi (fun i => (B i).lowerᶜ))ᶜ
    exact (MeasurableSet.univ_pi (fun i => (B i).measurable_lower.compl)).compl
  · change MeasurableSet (Set.univ.pi (fun i => (B i).lower))
    exact MeasurableSet.univ_pi (fun i => (B i).measurable_lower)

theorem groupedLower_mass {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : (i : I) → Set (X i × X i)}
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (low : Bool) :
    (Measure.infinitePi μ) (groupedLower B low) =
      if low then ∏ i, μ i (B i).lower else 1 - ∏ i, μ i (B i).lowerᶜ := by
  rw [Measure.infinitePi_eq_pi]
  cases low
  · change (Measure.pi μ) ((Set.univ.pi (fun i => (B i).lowerᶜ))ᶜ) =
      1 - ∏ i, μ i (B i).lowerᶜ
    rw [measure_compl (MeasurableSet.univ_pi fun i => (B i).measurable_lower.compl)
      (measure_ne_top _ _),measure_univ,Measure.pi_pi]
  · change (Measure.pi μ) (Set.univ.pi fun i => (B i).lower) = _
    exact Measure.pi_pi _ _

set_option maxHeartbeats 900000 in

theorem group_ordered_extreme {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : (i : I) → Set (X i × X i)} (hR : ∀ i, MeasurableSet (R i))
    (hRef : ∀ i x, (x,x) ∈ R i)
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (low : Bool)
    (hLow : (Measure.infinitePi μ) (groupedLower B low) ≠ 0)
    (hHigh : (Measure.infinitePi μ) (groupedLower B low)ᶜ ≠ 0) :
    ∃ G : OrderedBinaryReading (Measure.infinitePi μ)
      {p | ∀ i, (p.1 i,p.2 i) ∈ R i}, G.lower = groupedLower B low := by
  let D (i : I) := (B i).digits
  let P (i : I) (b : Bool) := (B i).law b
  let L (i : I) (b c : Bool) := (B i).transitions b c
  let r (i : I) := (B i).read
  let readWord (x : (i : I) → X i) (i : I) := r i (x i)
  let S : Set (I → Bool) := if low then {fun _ => false} else {fun _ => true}ᶜ
  have hD (i : I) : IsProbabilityMeasure (D i) := (B i).digits_probability
  have hP (i : I) (b : Bool) : IsProbabilityMeasure (P i b) := (B i).law_probability b
  have hLocal (i : I) (b c : Bool) :=
    (B i).transition_correct (hR i) (hRef i) b c
  have hL (i : I) (b c : Bool) : IsProbabilityMeasure (L i b c) := by
    constructor
    have hh := congrArg (fun q : Measure (X i) => q univ) (hLocal i b c).1
    change (L i b c).map Prod.fst univ = (P i b) univ at hh
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hh
    exact hh.trans (measure_univ (μ := P i b))
  have hRead (i : I) : Measurable (r i) := (B i).read_measurable
  have hReadWord : Measurable readWord :=
    Measurable.of_eval fun i => (hRead i).comp (measurable_pi_apply i)
  have hCal (i : I) (b : Bool) : (P i b).map (r i) = Measure.dirac b :=
    (B i).law_calibrated b
  have hWordLaw : (Measure.infinitePi μ).map readWord = Measure.infinitePi D :=
    Measure.infinitePi_map_pi μ hRead
  have hSe : MeasurableSet S := S.to_countable.measurableSet
  have hS : readWord ⁻¹' S = groupedLower B low := by
    have hfalse : readWord ⁻¹' {fun _ => false} = Set.univ.pi (fun i => (B i).lower) := by
      ext x
      simp only [Set.mem_preimage,mem_singleton_iff,Set.mem_univ_pi]
      refine ⟨fun hh i => ?_,fun hh => ?_⟩
      · have hw := congrFun hh i
        have he : x i ∈ (B i).read ⁻¹' {false} := hw
        rwa [(B i).read_false] at he
      · funext i
        have he : x i ∈ (B i).lower := hh i
        rwa [← (B i).read_false] at he
    have htrue : readWord ⁻¹' {fun _ => true} = Set.univ.pi (fun i => (B i).lowerᶜ) := by
      ext x
      simp only [Set.mem_preimage,mem_singleton_iff,Set.mem_univ_pi]
      refine ⟨fun hh i => ?_,fun hh => ?_⟩
      · have hw := congrFun hh i
        have he : x i ∈ (B i).read ⁻¹' {true} := hw
        rwa [(B i).read_true] at he
      · funext i
        have he : x i ∈ (B i).lowerᶜ := hh i
        rwa [← (B i).read_true] at he
    cases low
    · change readWord ⁻¹' {fun _ => true}ᶜ = (Set.univ.pi (fun i => (B i).lowerᶜ))ᶜ
      rw [Set.preimage_compl,htrue]
    · exact hfalse
  have hS' : readWord ⁻¹' Sᶜ = (groupedLower B low)ᶜ := by rw [Set.preimage_compl,hS]
  have hLow' : (Measure.infinitePi D) S ≠ 0 := by
    rwa [← hWordLaw,Measure.map_apply hReadWord hSe,hS]
  have hHigh' : (Measure.infinitePi D) Sᶜ ≠ 0 := by
    rwa [← hWordLaw,Measure.map_apply hReadWord hSe.compl,hS']
  have hE : S = {fun _ => false} ∨ Sᶜ = {fun _ => true} := by
    cases low
    · exact Or.inr (compl_compl _)
    · exact Or.inl rfl
  obtain ⟨Q,hQ₁,hQ₂,hQ⟩ := finite_product_extreme_reading_usable D P L
    (fun i b c => (hLocal i b c).1) (fun i b c => (hLocal i b c).2.1)
    R hR (fun i b c => (hLocal i b c).2.2) r hRead hCal S hE hLow' hHigh'
  let U := (unzip : ((i : I) → X i × X i) → ((i : I) → X i) × ((i : I) → X i))
  have hU : Measurable U := measurable_unzip
  have hMix : (fun i => (D i).bind (P i)) = μ := funext fun i => (B i).law_mixture
  change Q.map (Prod.fst ∘ U) = (Measure.infinitePi (fun i => (D i).bind (P i)))[|readWord ⁻¹' S] at hQ₁
  change Q.map (Prod.snd ∘ U) = (Measure.infinitePi (fun i => (D i).bind (P i)))[|readWord ⁻¹' Sᶜ] at hQ₂
  rw [← Measure.map_map measurable_fst hU,hMix,hS] at hQ₁
  rw [← Measure.map_map measurable_snd hU,hMix,hS'] at hQ₂
  refine ⟨⟨groupedLower B low,groupedLower_measurable B low,hLow,hHigh,Q.map U,hQ₁,hQ₂,?_⟩,rfl⟩
  have he : MeasurableSet {p : ((i : I) → X i) × ((i : I) → X i) |
      ∀ i, (p.1 i,p.2 i) ∈ R i} := by
    have h : {p : ((i : I) → X i) × ((i : I) → X i) | ∀ i, (p.1 i,p.2 i) ∈ R i} =
        ⋂ i : I, (fun p : ((i : I) → X i) × ((i : I) → X i) => (p.1 i,p.2 i)) ⁻¹' R i := by
      ext p; simp
    rw [h]
    exact MeasurableSet.iInter fun i => (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)) (hR i)
  change ∀ᵐ p ∂Q.map U, ∀ i, (p.1 i,p.2 i) ∈ R i
  rw [ae_map_iff hU.aemeasurable he]
  exact hQ

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

noncomputable def readingSideMass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {R : Set (X × X)} (B : OrderedBinaryReading μ R) (side : Bool) : ℝ≥0∞ :=
  if side then μ B.lower else μ B.lowerᶜ

theorem readingSideMass_toReal_compl {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {R : Set (X × X)}
    (B : OrderedBinaryReading μ R) (left : Bool) :
    (readingSideMass B (!left)).toReal = 1-(readingSideMass B left).toReal := by
  have hOne : (μ B.lower).toReal + (μ B.lowerᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union disjoint_compl_right B.measurable_lower.compl,
      union_compl_self,measure_univ,ENNReal.toReal_one]
  cases left <;> simp [readingSideMass] <;> linarith

theorem grouped_extreme_side_probability {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : (i : I) → Set (X i × X i)}
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (side : Bool) :
    (if side then (Measure.infinitePi μ) (groupedLower B side)
      else (Measure.infinitePi μ) (groupedLower B side)ᶜ) =
        ∏ i, readingSideMass (B i) side := by
  rw [Measure.infinitePi_eq_pi]
  cases side
  · change (Measure.pi μ) ((Set.univ.pi (fun i => (B i).lowerᶜ))ᶜ)ᶜ =
      ∏ i, μ i (B i).lowerᶜ
    rw [compl_compl,Measure.pi_pi]
  · change (Measure.pi μ) (Set.univ.pi (fun i => (B i).lower)) =
      ∏ i, μ i (B i).lower
    rw [Measure.pi_pi]

set_option maxHeartbeats 850000 in
theorem group_ordered_extreme_from_side_probability {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : (i : I) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {R : (i : I) → Set (X i × X i)}
    (hR : ∀ i, MeasurableSet (R i)) (hRef : ∀ i x, (x,x) ∈ R i)
    (B : (i : I) → OrderedBinaryReading (μ i) (R i)) (side : Bool)
    (h₀ : 0 < ∏ i, (readingSideMass (B i) side).toReal)
    (h₁ : (∏ i, (readingSideMass (B i) side).toReal) < 1) :
    ∃ G : OrderedBinaryReading (Measure.infinitePi μ) {p | ∀ i, (p.1 i,p.2 i) ∈ R i},
      (readingSideMass G side).toReal = ∏ i, (readingSideMass (B i) side).toReal := by
  let P := Measure.infinitePi μ
  let A := groupedLower B side
  have hP : P A + P Aᶜ = 1 := by
    rw [← measure_union disjoint_compl_right (groupedLower_measurable B side).compl,
      union_compl_self,measure_univ]
  have hEq : (if side then P A else P Aᶜ).toReal =
      ∏ i, (readingSideMass (B i) side).toReal := by
    exact (congrArg ENNReal.toReal (grouped_extreme_side_probability B side)).trans
      (ENNReal.toReal_prod _ _)
  have hLo : P A ≠ 0 := by
    intro he
    have hHi : P Aᶜ = 1 := by simpa [he] using hP
    cases side <;> simp [he,hHi] at hEq
    · linarith
    · linarith
  have hHi : P Aᶜ ≠ 0 := by
    intro he
    have hLo' : P A = 1 := by simpa [he] using hP
    cases side <;> simp [he,hLo'] at hEq
    · linarith
    · linarith
  obtain ⟨G,hG⟩ := group_ordered_extreme hR hRef B side hLo hHi
  refine ⟨G,?_⟩
  unfold readingSideMass
  rw [hG]
  exact hEq

theorem geometric_side_probability_caps {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {R : Set (X × X)}
    (B : OrderedBinaryReading μ R) (side : Bool) (ε : ℝ) (hε : 0 ≤ ε)
    (hLo : 1/2-ε/2 ≤ (readingSideMass B side).toReal)
    (hHi : (readingSideMass B side).toReal ≤ 1/2) (b : Bool) :
    B.digits {b} ≤ ENNReal.ofReal (1+ε) * fairDigit {b} := by
  have hOther := readingSideMass_toReal_compl B side
  have hD : (B.digits {b}).toReal ≤ (1+ε)/2 := by
    cases side <;> cases b
    all_goals first | rw [B.digits_false] | rw [B.digits_true]
    all_goals simp [readingSideMass] at hLo hHi hOther
    all_goals linarith
  have hPr : IsProbabilityMeasure B.digits := B.digits_probability
  have hB := ENNReal.ofReal_le_ofReal hD
  rw [ENNReal.ofReal_toReal (measure_ne_top B.digits {b}),ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at hB
  have hFair : fairDigit {b} = (2⁻¹ : ℝ≥0∞) := by
    simpa only [fairDigit,one_div,Fintype.card_bool,Nat.cast_ofNat] using uniformOn_singleton_mass b
  simpa only [hFair,ENNReal.ofReal_ofNat,div_eq_mul_inv] using hB

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set ProbabilityTheory

namespace InvariantsUniversality.Transport.ProductMonge

set_option maxHeartbeats 1500000 in
theorem forward_pair_atomless_real_product_all_factors_have_atoms
    (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)]
    (hAtoms : ∀ i, ∃ x, μ i {x} ≠ 0) :
    ∃ (S : (ℕ → ℝ) → ℕ → ℝ) (U : (ℕ → ℝ) → ℝ),
      Measurable S ∧ Measurable U ∧
      (Measure.infinitePi μ).map (fun x => (S x,U x)) =
        (Measure.infinitePi μ).prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂Measure.infinitePi μ, ∀ᶠ i in atTop, x i ≤ S x i) := by
  obtain ⟨e,he,left,B,hp₀,hp₁,hDiv⟩ := nondegenerate_median_readout_bank μ hAtoms
  let p (i : ℕ) := orientedMinorityMass (B i) left
  have hp (i : ℕ) : p i = (readingSideMass (B i) left).toReal := by
    cases left <;> rfl
  let ε (i : ℕ) := (1/2 : ℝ)^(i+2)
  have hε (i : ℕ) : 0 < ε i := pow_pos (by norm_num) _
  have hεLe (i : ℕ) : ε i ≤ 1/4 := by
    have hpow : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle := mul_le_mul_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 1/4)
    calc
      ε i = (1/2 : ℝ)^i * (1/4) := by unfold ε; rw [pow_add]; norm_num
      _ ≤ 1/4 := by simpa only [one_mul] using hle
  obtain ⟨d₀,d₁,a,b,ha,hb,_,_,hRarePos,hRareUpper,hNear⟩ :=
    near_fair_blocks_from_positive_minorities p ε hp₀ hp₁ hDiv hε
  let a₀ : DepBlockName (fun j => Fin (d₀ j)) → ℕ := e ∘ a
  have ha₀ : Injective a₀ := he.comp ha
  let X₀ (j : ℕ) := Fin (d₀ j) → ℝ
  let μ₀ (j : ℕ) := Measure.infinitePi (fun k : Fin (d₀ j) => μ (a₀ ⟨j,k⟩))
  let R₀ (j : ℕ) : Set (X₀ j × X₀ j) := {w | ∀ k, w.1 k ≤ w.2 k}
  have hR₀ (j : ℕ) : MeasurableSet (R₀ j) := by
    have heq : R₀ j = ⋂ k : Fin (d₀ j), {w : X₀ j × X₀ j | w.1 k ≤ w.2 k} := by
      ext w; simp [R₀]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)
  have hRef₀ (j : ℕ) (x : X₀ j) : (x,x) ∈ R₀ j := fun _ => le_rfl
  let q (j : ℕ) := ∏ k : Fin (d₀ j), p (a ⟨j,k⟩)
  have hB₀ (j : ℕ) : ∃ G : OrderedBinaryReading (μ₀ j) (R₀ j),
      (readingSideMass G left).toReal = q j := by
    let A (k : Fin (d₀ j)) := B (a ⟨j,k⟩)
    have hA : (∏ k, (readingSideMass (A k) left).toReal) = q j := by
      apply Finset.prod_congr rfl
      intro k _
      exact (hp (a ⟨j,k⟩)).symm
    exact (group_ordered_extreme_from_side_probability (fun _ => realProductOrder_measurable)
      (fun _ x => by change x ≤ x; exact le_rfl) A left (hA.symm ▸ hRarePos j)
      (hA.symm ▸ (hRareUpper j).trans_lt (by norm_num))).imp fun _ h => h.trans hA
  choose B₀ hB₀ using hB₀
  let X₁ (j : ℕ) := (k : Fin (d₁ j)) → X₀ (b ⟨j,k⟩)
  let μ₁ (j : ℕ) := Measure.infinitePi (fun k : Fin (d₁ j) => μ₀ (b ⟨j,k⟩))
  let R₁ (j : ℕ) : Set (X₁ j × X₁ j) :=
    {w | ∀ k : Fin (d₁ j), (w.1 k,w.2 k) ∈ R₀ (b ⟨j,k⟩)}
  have hR₁ (j : ℕ) : MeasurableSet (R₁ j) := by
    have heq : R₁ j = ⋂ k : Fin (d₁ j),
        (fun w : X₁ j × X₁ j => (w.1 k,w.2 k)) ⁻¹' R₀ (b ⟨j,k⟩) := by
      ext w; simp [R₁]
    rw [heq]
    exact MeasurableSet.iInter fun k => (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)) (hR₀ (b ⟨j,k⟩))
  have hRef₁ (j : ℕ) (x : X₁ j) : (x,x) ∈ R₁ j := fun k => hRef₀ _ _
  let r (j : ℕ) := ∏ k : Fin (d₁ j), (1-q (b ⟨j,k⟩))
  have hRLo (j : ℕ) : 1/2-ε j/2 ≤ r j := (hNear j).1
  have hRHi (j : ℕ) : r j ≤ 1/2 := (hNear j).2
  have hB₁ (j : ℕ) : ∃ G : OrderedBinaryReading (μ₁ j) (R₁ j),
      (readingSideMass G (!left)).toReal = r j := by
    let A (k : Fin (d₁ j)) := B₀ (b ⟨j,k⟩)
    have hA : (∏ k, (readingSideMass (A k) (!left)).toReal) = r j := by
      apply Finset.prod_congr rfl
      intro k _
      exact (readingSideMass_toReal_compl (A k) left).trans
        (congrArg (fun z : ℝ => 1-z) (hB₀ (b ⟨j,k⟩)))
    have hPos : 0 < r j := by linarith [hRLo j,hεLe j]
    have hSmall : r j < 1 := (hRHi j).trans_lt (by norm_num)
    exact (group_ordered_extreme_from_side_probability
      (fun k => hR₀ (b ⟨j,k⟩)) (fun k x => hRef₀ (b ⟨j,k⟩) x) A (!left)
      (hA.symm ▸ hPos) (hA.symm ▸ hSmall)).imp fun _ h => h.trans hA
  choose B₁ hB₁ using hB₁
  have hCap (j : ℕ) (c : Bool) : (B₁ j).digits {c} ≤
      ENNReal.ofReal (1+(1/2 : ℝ)^(j+2)) * fairDigit {c} :=
    geometric_side_probability_caps (B₁ j) (!left) (ε j) (hε j).le
      ((hB₁ j).symm ▸ hRLo j) ((hB₁ j).symm ▸ hRHi j) c
  have hμ₀ (j : ℕ) : IsProbabilityMeasure (μ₀ j) := by unfold μ₀; infer_instance
  have hμ₁ (j : ℕ) : IsProbabilityMeasure (μ₁ j) := by unfold μ₁; infer_instance
  have hs₁ (j : ℕ) : StandardBorelSpace (X₁ j) := by unfold X₁ X₀; infer_instance
  have hn₁ (j : ℕ) : Nonempty (X₁ j) := by unfold X₁ X₀; infer_instance
  have he₁ (j : ℕ) : MeasurableEq (X₁ j) := by unfold X₁ X₀; infer_instance
  obtain ⟨S₁,U₁,hS₁,hU₁,hLaw₁,hOrd₁⟩ :=
    forward_pair_from_nearly_fair_physical_readings μ₁ R₁ hR₁ hRef₁ B₁ hCap
  obtain ⟨S₀,U₀,hS₀,hU₀,hLaw₀,hOrd₀⟩ :=
    lift_dep_block_pair_to_original_coordinates hb μ₀ ConditionalRead.uniformReal
      (fun i x y => (x,y) ∈ R₀ i) hRef₀ hS₁ hU₁ hLaw₁ hOrd₁
  exact lift_dep_block_pair_to_original_coordinates ha₀ μ ConditionalRead.uniformReal
    (fun _ x y => x ≤ y) (fun _ _ => le_rfl) hS₀ hU₀ hLaw₀ hOrd₀

theorem forward_pair_atomless_real_product
    (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)] :
    ∃ (S : (ℕ → ℝ) → ℕ → ℝ) (U : (ℕ → ℝ) → ℝ),
      Measurable S ∧ Measurable U ∧
      (Measure.infinitePi μ).map (fun x => (S x,U x)) =
        (Measure.infinitePi μ).prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂Measure.infinitePi μ, ∀ᶠ i in atTop, x i ≤ S x i) := by
  classical
  by_cases h : ∀ i, ∃ x, μ i {x} ≠ 0
  · exact forward_pair_atomless_real_product_all_factors_have_atoms μ h
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hDiffuse : NullSingletonClass (μ i) := ⟨hi⟩
    obtain ⟨S,U,hS,hU,hEq,hLaw⟩ := forward_spare_of_atomless_coordinate μ i
    exact ⟨S,U,hS,hU,hLaw,ae_of_all _ fun x =>
      (eventually_gt_atTop i).mono fun j hj => (hEq x j (ne_of_gt hj)).symm.le⟩

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

theorem replay_dominates_score_from_forward_pair
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (D : Set (X × Y)) (hD : MeasurableSet D) (R : X → X → Prop)
    (hTrans : ∀ x x' y, R x x' → (x',y) ∈ D → (x,y) ∈ D)
    {S : X → X} {U : X → ℝ}
    (hS : Measurable S) (hU : Measurable U)
    (hPair : μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal)
    (hForward : ∀ᵐ x ∂μ, R x (S x))
    (Q : Measure (X × Y)) (hQ₁ : Q.map Prod.fst = μ) (hQ₂ : Q.map Prod.snd = ν) :
    ∃ T : X → Y, Measurable T ∧ μ.map T = ν ∧
      Q.real D ≤ μ.real ((fun x => (x,T x)) ⁻¹' D) := by
  have hQFin : IsFiniteMeasure Q := by
    constructor
    have he := congrArg (fun ξ : Measure X => ξ univ) hQ₁
    change Q.map Prod.fst univ = μ univ at he
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at he
    exact he.trans_lt (measure_lt_top μ univ)
  obtain ⟨K,hK,hKlaw⟩ := ConditionalRead.exists_standardBorel_replay Q
  change ((Q.map Prod.fst).prod ConditionalRead.uniformReal).map (fun z => (z.1,K z)) = Q at hKlaw
  rw [hQ₁] at hKlaw
  let G (x : X) := (S x,U x)
  let H (z : X × ℝ) := (z.1,K z)
  let J := H ∘ G
  let T := K ∘ G
  have hG : Measurable G := hS.prodMk hU
  have hH : Measurable H := measurable_fst.prodMk hK
  have hJ : Measurable J := hH.comp hG
  have hT : Measurable T := hK.comp hG
  have hJlaw : μ.map J = Q := by
    change μ.map (H ∘ G) = Q
    rw [← Measure.map_map hH hG,hPair]
    exact hKlaw
  refine ⟨T,hT,?_,?_⟩
  · change μ.map (Prod.snd ∘ J) = ν
    rw [← Measure.map_map measurable_snd hJ,hJlaw,hQ₂]
  · have hsub : J ⁻¹' D ≤ᵐ[μ] ((fun x => (x,T x)) ⁻¹' D) :=
      hForward.mono fun x hx hxD => hTrans x (S x) (T x) hx hxD
    rw [← hJlaw,measureReal_def,Measure.map_apply hJ hD]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)

noncomputable def deterministicTestScores {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (D : Set (X × Y)) : Set ℝ :=
  {v | ∃ T : X → Y, Measurable T ∧ μ.map T = ν ∧ μ.real ((fun x => (x,T x)) ⁻¹' D) = v}

noncomputable def randomizedTestScores {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (D : Set (X × Y)) : Set ℝ :=
  {v | ∃ Q : Measure (X × Y), Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧ Q.real D = v}

theorem exact_values_and_attainment_from_forward_pair {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (D : Set (X × Y)) (hD : MeasurableSet D) (R : X → X → Prop)
    (hTrans : ∀ x x' y, R x x' → (x',y) ∈ D → (x,y) ∈ D)
    {S : X → X} {U : X → ℝ}
    (hS : Measurable S) (hU : Measurable U)
    (hPair : μ.map (fun x => (S x,U x)) = μ.prod ConditionalRead.uniformReal)
    (hForward : ∀ᵐ x ∂μ, R x (S x)) :
    let A := deterministicTestScores μ ν D
    let B := randomizedTestScores μ ν D
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  let A := deterministicTestScores μ ν D
  let B := randomizedTestScores μ ν D
  change sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B))
  have hY : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  have hAB : A ⊆ B := by
    rintro _ ⟨T,hT,hTarget,rfl⟩
    let J (x : X) := (x,T x)
    have hJ : Measurable J := measurable_id.prodMk hT
    refine ⟨μ.map J,?_,?_,?_⟩
    · rw [Measure.map_map measurable_fst hJ]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd hJ]
      exact hTarget
    · rw [measureReal_def,Measure.map_apply hJ hD,← measureReal_def]
  have hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
    rintro _ ⟨q,hq₁,hq₂,rfl⟩
    obtain ⟨T,hT,hTarget,hScore⟩ :=
      replay_dominates_score_from_forward_pair μ ν D hD R hTrans hS hU hPair hForward q hq₁ hq₂
    exact ⟨_,⟨T,hT,hTarget,rfl⟩,hScore⟩
  have hB : B.Nonempty := by
    exact ⟨(μ.prod ν).real D,μ.prod ν,measurePreserving_fst.map_eq,measurePreserving_snd.map_eq,rfl⟩
  have hA : A.Nonempty := by
    obtain ⟨b,hb⟩ := hB
    obtain ⟨a,ha,_⟩ := hBA b hb
    exact ⟨a,ha⟩
  have hBd : BddAbove B := by
    refine ⟨1,?_⟩
    rintro _ ⟨q,hq₁,_,rfl⟩
    have hq : IsProbabilityMeasure q := by
      refine ⟨?_⟩
      have h := congrArg (fun p : Measure X => p univ) hq₁
      rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
      exact h.trans measure_univ
    exact measureReal_le_one
  have hAd : BddAbove A := hBd.mono hAB
  have heq : sSup A = sSup B := by
    refine le_antisymm (csSup_le hA (fun a ha => le_csSup hBd (hAB ha))) ?_
    apply csSup_le hB
    intro b hb
    obtain ⟨a,ha,h⟩ := hBA b hb
    exact h.trans (le_csSup hAd ha)
  refine ⟨heq,?_⟩
  constructor
  · intro h
    rw [← heq]
    exact hAB h
  · intro h
    obtain ⟨a,ha,h⟩ := hBA _ h
    have he : a = sSup B := le_antisymm (le_csSup hBd (hAB ha)) h
    rw [heq,← he]
    exact ha

end InvariantsUniversality.Transport.ProductMonge

open scoped Classical ENNReal
open Function Filter MeasureTheory Set

namespace InvariantsUniversality.Transport.ProductMonge

def EventuallyInheritedRealLE {X : ℕ → Type*} (e : (i : ℕ) → X i → ℝ)
    (x y : (i : ℕ) → X i) : Prop :=
  ∀ᶠ i in atTop, e i (x i) ≤ e i (y i)

theorem eventuallyInheritedRealLE_trans {X : ℕ → Type*} (e : (i : ℕ) → X i → ℝ)
    {x y z : (i : ℕ) → X i}
    (hxy : EventuallyInheritedRealLE e x y) (hyz : EventuallyInheritedRealLE e y z) :
    EventuallyInheritedRealLE e x z := by
  unfold EventuallyInheritedRealLE at *
  filter_upwards [hxy,hyz] with i ha hb
  exact ha.trans hb

theorem eventuallyInheritedRealLE_measurable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (e : (i : ℕ) → X i → ℝ) (he : ∀ i, Measurable (e i)) :
    MeasurableSet {z : ((i : ℕ) → X i) × ((i : ℕ) → X i) |
      EventuallyInheritedRealLE e z.1 z.2} := by
  have hEq : {z : ((i : ℕ) → X i) × ((i : ℕ) → X i) | EventuallyInheritedRealLE e z.1 z.2} =
      ⋃ n : ℕ, ⋂ i : ℕ, {z : ((i : ℕ) → X i) × ((i : ℕ) → X i) |
        n ≤ i → e i (z.1 i) ≤ e i (z.2 i)} := by
    ext z
    simp only [Set.mem_ofPred_eq,EventuallyInheritedRealLE,eventually_atTop,mem_iUnion,mem_iInter]
  rw [hEq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
  by_cases hi : n ≤ i
  · have h₁ : Measurable (fun z : ((i : ℕ) → X i) × ((i : ℕ) → X i) => e i (z.1 i)) :=
      (he i).comp ((measurable_pi_apply i).comp measurable_fst)
    have h₂ : Measurable (fun z : ((i : ℕ) → X i) × ((i : ℕ) → X i) => e i (z.2 i)) :=
      (he i).comp ((measurable_pi_apply i).comp measurable_snd)
    simpa only [hi,true_implies] using measurableSet_le h₁ h₂
  · have hU : {z : ((i : ℕ) → X i) × ((i : ℕ) → X i) |
        n ≤ i → e i (z.1 i) ≤ e i (z.2 i)} = Set.univ := by ext; simp [hi]
    rw [hU]
    exact MeasurableSet.univ

set_option maxHeartbeats 1100000 in

theorem forward_pair_atomless_Borel_suborders {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nonempty (X i)]
    (e : (i : ℕ) → X i → ℝ) (he : ∀ i, MeasurableEmbedding (e i))
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)] :
    ∃ (S : (∀ i, X i) → (∀ i, X i)) (U : (∀ i, X i) → ℝ),
      Measurable S ∧ Measurable U ∧
      (Measure.infinitePi μ).map (fun x => (S x,U x)) =
        (Measure.infinitePi μ).prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂Measure.infinitePi μ, EventuallyInheritedRealLE e x (S x)) := by
  let A := (i : ℕ) → X i
  let B := ℕ → ℝ
  let P := Measure.infinitePi μ
  let F (x : A) (i : ℕ) := e i (x i)
  let J (y : B) (i : ℕ) := (he i).invFun (y i)
  have hF : Measurable F := Measurable.of_eval fun i => (he i).measurable.comp (measurable_pi_apply i)
  have hJ : Measurable J := Measurable.of_eval fun i => (he i).measurable_invFun.comp (measurable_pi_apply i)
  have hLeft (x : A) : J (F x) = x := funext fun i => (he i).leftInverse_invFun (x i)
  have hInject : Injective F := Function.LeftInverse.injective hLeft
  have hRange : MeasurableSet (range F) := by
    have heq : range F = ⋂ i : ℕ, (fun y : B => y i) ⁻¹' range (e i) := by
      ext y
      simp only [Set.mem_range,mem_iInter,Set.mem_preimage]
      constructor
      · rintro ⟨x,rfl⟩ i
        exact ⟨x i,rfl⟩
      · intro hy
        refine ⟨J y,?_⟩
        funext i
        obtain ⟨x,hx⟩ := hy i
        change e i ((he i).invFun (y i)) = y i
        rw [← hx,(he i).leftInverse_invFun x]
    rw [heq]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (he i).measurableSet_range
  let Q := P.map F
  let ν (i : ℕ) := (μ i).map (e i)
  have hν (i : ℕ) : IsProbabilityMeasure (ν i) := by
    constructor
    change ((μ i).map (e i)) Set.univ = 1
    rw [Measure.map_apply (he i).measurable MeasurableSet.univ,preimage_univ,measure_univ]
  have hQ : Q = Measure.infinitePi ν := Measure.infinitePi_map_pi μ (fun i => (he i).measurable)
  have hNo : NullSingletonClass (Measure.infinitePi ν) := by
    rw [← hQ]
    constructor
    intro y
    change P.map F {y} = 0
    rw [Measure.map_apply hF (measurableSet_singleton y)]
    by_cases hy : y ∈ range F
    · obtain ⟨x,rfl⟩ := hy
      have heq : F ⁻¹' {F x} = {x} := by rw [← Set.image_singleton,hInject.preimage_image]
      rw [heq]
      exact measure_singleton x
    · have heq : F ⁻¹' {y} = ∅ := by
        ext x
        simp only [Set.mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
        exact fun h => hy ⟨x,h⟩
      rw [heq,measure_empty]
  obtain ⟨s,u,hs,hu,hLaw,hOrder⟩ := forward_pair_atomless_real_product ν
  rw [← hQ] at hLaw hOrder
  let G (y : B) := (s y,u y)
  let S (x : A) := J (s (F x))
  let U (x : A) := u (F x)
  have hG : Measurable G := hs.prodMk hu
  have hJmap : Q.map J = P := by
    change (P.map F).map J = P
    rw [Measure.map_map hJ hF,show J ∘ F = id from funext hLeft,Measure.map_id]
  have hSmap : Q.map s = Q := by
    have heq := congrArg (fun m : Measure (B × ℝ) => m.map Prod.fst) hLaw
    change (Q.map G).map Prod.fst = _ at heq
    rw [Measure.map_map measurable_fst hG,Measure.map_fst_prod,measure_univ,one_smul] at heq
    exact heq
  have hOnRange : ∀ᵐ y ∂Q, y ∈ range F := by
    change ∀ᵐ y ∂P.map F, y ∈ range F
    have hMe : MeasurableSet {y : B | y ∈ range F} := hRange
    rw [ae_map_iff hF.aemeasurable hMe]
    exact ae_of_all _ fun x => ⟨x,rfl⟩
  have hImage : ∀ᵐ x ∂P, s (F x) ∈ range F := by
    refine ae_of_ae_map (p := fun y => y ∈ range F) (hs.comp hF).aemeasurable ?_
    rw [← Measure.map_map hs hF,show P.map F = Q from rfl,hSmap]
    exact hOnRange
  have hOrder' : ∀ᵐ x ∂P, ∀ᶠ i in atTop, F x i ≤ s (F x) i :=
    ae_of_ae_map hF.aemeasurable hOrder
  refine ⟨S,U,hJ.comp (hs.comp hF),hu.comp hF,?_,?_⟩
  · change P.map (Prod.map J id ∘ G ∘ F) = _
    rw [← Measure.map_map (hJ.prodMap measurable_id) (hG.comp hF),← Measure.map_map hG hF]
    change (Q.map G).map (Prod.map J id) = _
    rw [hLaw,← Measure.map_prod_map _ _ hJ measurable_id,hJmap,Measure.map_id]
  · filter_upwards [hOrder',hImage] with x hx hy
    obtain ⟨z,hz⟩ := hy
    have hh : F (S x) = s (F x) := by
      change F (J (s (F x))) = s (F x)
      rw [← hz,hLeft]
    exact hx.mono fun i hi => by
      change F x i ≤ F (S x) i
      rwa [hh]

theorem product_sources_values_and_attainment {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] [∀ i, StandardBorelSpace (X i)]
    (e : (i : ℕ) → X i → ℝ) (he : ∀ i, MeasurableEmbedding (e i))
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)]
    (ν : Measure (∀ i, X i)) [IsProbabilityMeasure ν] :
    let D : Set (((i : ℕ) → X i) × ((i : ℕ) → X i)) :=
      {p | EventuallyInheritedRealLE e p.1 p.2}
    let A := deterministicTestScores (Measure.infinitePi μ) ν D
    let B := randomizedTestScores (Measure.infinitePi μ) ν D
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  obtain ⟨S,U,hS,hU,hLaw,hOrd⟩ := forward_pair_atomless_Borel_suborders e he μ
  exact exact_values_and_attainment_from_forward_pair (Measure.infinitePi μ) ν _
    (eventuallyInheritedRealLE_measurable e (fun i => (he i).measurable)) (EventuallyInheritedRealLE e)
    (fun _ _ _ h₁ h₂ => eventuallyInheritedRealLE_trans e h₁ h₂) hS hU hLaw hOrd

theorem product_sources_Borel_subsets_values_and_attainment
    (E : ℕ → Set ℝ) (hE : ∀ i, MeasurableSet (E i))
    (μ : (i : ℕ) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)]
    (ν : Measure (∀ i, E i)) [IsProbabilityMeasure ν] :
    let D : Set (((i : ℕ) → E i) × ((i : ℕ) → E i)) :=
      {p | ∀ᶠ i in atTop, (p.1 i : ℝ) ≤ (p.2 i : ℝ)}
    let A := deterministicTestScores (Measure.infinitePi μ) ν D
    let B := randomizedTestScores (Measure.infinitePi μ) ν D
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  have hStd (i : ℕ) : StandardBorelSpace (E i) := (hE i).standardBorel
  have hN (i : ℕ) : Nonempty (E i) := nonempty_of_isProbabilityMeasure (μ i)
  let inc (i : ℕ) (x : E i) : ℝ := x.val
  have hi (i : ℕ) : MeasurableEmbedding (inc i) :=
    MeasurableEmbedding.subtype_coe (hE i)
  exact product_sources_values_and_attainment inc hi μ ν

theorem product_sources_other_target_values_and_attainment {X : ℕ → Type*} {Y : Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : (i : ℕ) → X i → ℝ) (he : ∀ i, MeasurableEmbedding (e i))
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (D : Set (((i : ℕ) → X i) × Y)) (hD : MeasurableSet D)
    (hMonotone : ∀ x x' y, EventuallyInheritedRealLE e x x' → (x',y) ∈ D → (x,y) ∈ D) :
    let A := deterministicTestScores (Measure.infinitePi μ) ν D
    let B := randomizedTestScores (Measure.infinitePi μ) ν D
    sSup A = sSup B ∧ ((sSup A ∈ A) ↔ (sSup B ∈ B)) := by
  obtain ⟨S,U,hS,hU,hLaw,hOrd⟩ := forward_pair_atomless_Borel_suborders e he μ
  exact exact_values_and_attainment_from_forward_pair (Measure.infinitePi μ) ν D hD
    (EventuallyInheritedRealLE e) hMonotone hS hU hLaw hOrd

theorem forward_pair_atomless_Borel_suborders_AC_prior {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] [∀ i, StandardBorelSpace (X i)]
    (e : (i : ℕ) → X i → ℝ) (he : ∀ i, MeasurableEmbedding (e i))
    (μ : (i : ℕ) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [NullSingletonClass (Measure.infinitePi μ)] (ρ : Measure (∀ i, X i))
    [IsFiniteMeasure ρ] (hρ : ρ ≪ Measure.infinitePi μ) :
    ∃ (S : (∀ i, X i) → (∀ i, X i)) (U : (∀ i, X i) → ℝ),
      Measurable S ∧ Measurable U ∧ ρ.map (fun x => (S x,U x)) =
        ρ.prod ConditionalRead.uniformReal ∧
      (∀ᵐ x ∂ρ, EventuallyInheritedRealLE e x (S x)) := by
  obtain ⟨s,u,hs,hu,hLaw,hOrd⟩ := forward_pair_atomless_Borel_suborders e he μ
  obtain ⟨S,U,hS,hU,hOut,hTail⟩ := restore_pair_after_product_density_change μ ρ hρ hs hu hLaw
  refine ⟨S,U,hS,hU,hOut,?_⟩
  have hOrd' : ∀ᵐ x ∂ρ, EventuallyInheritedRealLE e x (s x) := hOrd.filter_mono hρ.ae_le
  filter_upwards [hOrd',hTail] with x hx htail
  obtain ⟨n,hn⟩ := htail
  unfold EventuallyInheritedRealLE at *
  filter_upwards [hx,eventually_ge_atTop n] with i hi hi'
  rwa [← hn i hi']

end InvariantsUniversality.Transport.ProductMonge

#print axioms InvariantsUniversality.Transport.ProductMonge.forward_pair_atomless_real_product
#print axioms InvariantsUniversality.Transport.ProductMonge.forward_pair_atomless_Borel_suborders
#print axioms InvariantsUniversality.Transport.ProductMonge.product_sources_values_and_attainment
#print axioms InvariantsUniversality.Transport.ProductMonge.product_sources_Borel_subsets_values_and_attainment
#print axioms InvariantsUniversality.Transport.ProductMonge.product_sources_other_target_values_and_attainment
#print axioms InvariantsUniversality.Transport.ProductMonge.forward_pair_atomless_Borel_suborders_AC_prior
