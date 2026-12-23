module
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
import all SharpRepairFrontierFractional
public import SharpRepairPhysicalAccount
import all SharpRepairPhysicalAccount
public import SharpRepairFrontierSharpScope
import all SharpRepairFrontierSharp
public import Mathlib.MeasureTheory.Measure.SubFinite

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

/-- The book's probability completion is a physical equality of the
two finite residual total masses. -/
theorem completion_residual_equal_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ univ = ν univ) {A : Set X} (mA : MeasurableSet A)
    {T : X → Y} (mT : Measurable T) (cap : (μ.restrict A).map T ≤ ν) :
    μ.restrict Aᶜ univ = (ν - (μ.restrict A).map T) univ := by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,measure_compl mA (measure_ne_top _ _),
    Measure.sub_apply MeasurableSet.univ cap,Measure.map_apply mT MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,hm]

/-- Paste an exact sampler on the residual budget without changing any
value of the old partial map. -/
theorem completion_paste_exact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A : Set X} (mA : MeasurableSet A) {T U : X → Y} (mT : Measurable T) (mU : Measurable U)
    (cap : (μ.restrict A).map T ≤ ν) (hU : (μ.restrict Aᶜ).map U = ν - (μ.restrict A).map T) :
    ∃ F : X → Y, Measurable F ∧ μ.map F = ν ∧ (∀ x ∈ A, F x = T x) := by
  classical
  let F (x : X) := if x ∈ A then T x else U x
  have mF : Measurable F := mT.ite mA mU
  refine ⟨F,mF,?_,fun x hx => ite_eq_left hx⟩
  have h1 : (μ.restrict A).map F = (μ.restrict A).map T :=
    Measure.map_congr ((ae_restrict_mem mA).mono fun x hx => ite_eq_left hx)
  have h2 : (μ.restrict Aᶜ).map F = (μ.restrict Aᶜ).map U :=
    Measure.map_congr ((ae_restrict_mem mA.compl).mono fun x hx => ite_eq_right hx)
  calc
    μ.map F = ((μ.restrict A) + (μ.restrict Aᶜ)).map F :=
      congrArg (fun α => α.map F) (Measure.restrict_add_restrict_compl mA).symm
    _ = ν := by
      rw [Measure.map_add _ _ mF,h1,h2,hU,add_comm,Measure.sub_add_cancel_of_le cap]

#print axioms completion_residual_equal_mass
#print axioms completion_paste_exact


/-- Normalize only when the common residual mass is positive. This
tool needs exactly the checked standard-Borel read/sample pair on
probability laws, not a fiberwise stochastic choice. -/
theorem sample_equal_finite_totals {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] (α : Measure X) (β : Measure Y) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hαβ : α univ = β univ) [NullSingletonClass α]
    (hSample : ∀ (a : Measure X) (b : Measure Y), IsProbabilityMeasure a → IsProbabilityMeasure b →
      NullSingletonClass a → ∃ f : X → Y, Measurable f ∧ a.map f = b) :
    ∃ f : X → Y, Measurable f ∧ α.map f = β := by
  by_cases h0 : α univ = 0
  · have hα : α = 0 := Measure.measure_univ_eq_zero.mp h0
    have hβ : β = 0 := Measure.measure_univ_eq_zero.mp (hαβ.symm.trans h0)
    refine ⟨fun _ => Classical.choice ‹Nonempty Y›,measurable_const,?_⟩
    rw [hα,hβ,Measure.map_zero]
  let r := α univ
  have hrt : r ≠ ∞ := measure_ne_top α _
  let a : Measure X := r⁻¹ • α
  let b : Measure Y := r⁻¹ • β
  have ha : IsProbabilityMeasure a := ⟨by
    rw [Measure.smul_apply, smul_eq_mul,ENNReal.inv_mul_cancel h0 hrt]⟩
  have hb : IsProbabilityMeasure b := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,← hαβ,ENNReal.inv_mul_cancel h0 hrt]⟩
  have hd : NullSingletonClass a := ⟨fun x => by rw [Measure.smul_apply,measure_singleton,smul_zero]⟩
  obtain ⟨f,hf,he⟩ := hSample a b ha hb hd
  have eα : r • a = α := by
    rw [show a = r⁻¹ • α from rfl,smul_smul,ENNReal.mul_inv_cancel h0 hrt,one_smul]
  have eβ : r • b = β := by
    rw [show b = r⁻¹ • β from rfl,smul_smul,ENNReal.mul_inv_cancel h0 hrt,one_smul]
  refine ⟨f,hf,?_⟩
  calc
    α.map f = (r • a).map f := congrArg (fun m => m.map f) eα.symm
    _ = r • (a.map f) := Measure.map_smul _ hf.aemeasurable
    _ = β := he ▸ eβ

#print axioms sample_equal_finite_totals
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

/-- A complete edge pullback on the active endpoints cannot increase
shortcut-free depth. In particular duplicating a target into active
integer slots, or restricting to the two invariant conull cores, does
not allow a single additional shortcut-free order. -/
theorem physicalRepairDepth_active_pullback
    {X Y X' Y' : Type*} (R : Set (X × Y)) (f : X' → X) (g : Y' → Y)
    (A : Set X') (B : Set Y') :
    physicalRepairDepth {p : X' × Y' | p.1 ∈ A ∧ p.2 ∈ B ∧ (f p.1,g p.2) ∈ R} ≤
      physicalRepairDepth R := by
  apply (physicalRepairDepth_le_iff _ _).2
  intro p ha hs
  let q := p.map (pairMap f g)
  have hp : IsAlternating (fun x y => (f x,g y) ∈ R) p :=
    ⟨ha.1,fun e he => (ha.2.1 e he).2.2,fun e he => (ha.2.2 e he).2.2⟩
  have hq : IsAlternating (fun x y => (x,y) ∈ R) q :=
    (alternating_pairMap_iff (fun x y => (x,y) ∈ R) f g p).2 hp
  have hps : IsShortcutFree (fun x y => (f x,g y) ∈ R) p := by
    intro l u m v r hp h
    have hu : u ∈ p := by rw [hp]; simp
    have hv : v ∈ p := by rw [hp]; simp
    exact hs l u m v r hp ⟨(ha.2.1 u hu).1,(ha.2.1 v hv).2.1,h⟩
  have hqs : IsShortcutFree (fun x y => (x,y) ∈ R) q :=
    shortcutFree_pairMap (fun x y => (x,y) ∈ R) f g p hps
  have h := (physicalRepairDepth_le_iff R _).1 le_rfl q hq hqs
  simpa only [q,List.length_map] using h

#print axioms physicalRepairDepth_active_pullback

end InvariantsUniversality.Transport.SharpRepair


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier
open InvariantsUniversality.Transport.SharpRepair

/-- A legal residual route from an accessible source brings its actual
last target into the next alternating neighborhood. The order is the
number of physical matched backward edges, not the number of positions. -/
theorem slot_path_last_reachable_from {X Y : Type*} (R : X → Y → Prop)
    (f : X → Y ⊕ Unit) (w : X × Y) (tail : List (X × Y)) (s : ℕ) (y : Y)
    (hF : ∀ e ∈ w :: tail, R e.1 e.2)
    (hB : ∀ e ∈ pathBackward (w :: tail), f e.1 = .inl e.2)
    (hStart : w.1 ∈ slotReach R f s) (hLast : pathLast (w :: tail) = some y) :
    y ∈ slotNbr R (slotReach R f (s+tail.length)) := by
  induction tail generalizing w s with
  | nil =>
    have he : w.2 = y := by simpa [pathLast] using hLast
    subst y
    exact ⟨w.1,hStart,hF w (List.mem_cons_self)⟩
  | cons v Q ih =>
    have hw : R w.1 w.2 := hF w List.mem_cons_self
    have hv : f v.1 = .inl w.2 := hB (v.1,w.2) (by rw [pathBackward]; exact List.mem_cons_self)
    have hn : v.1 ∈ slotReach R f (s+1) :=
      Or.inr ⟨w.2,⟨w.1,hStart,hw⟩,hv.symm⟩
    have hs : pathLast (v :: Q) = some y := by simpa [pathLast] using hLast
    have hh := ih v (s+1) (fun e he => hF e (List.mem_cons_of_mem _ he))
      (fun e he => hB e (by rw [pathBackward]; exact List.mem_cons_of_mem _ he)) hn hs
    have hsum : s+(v::Q).length = (s+1)+Q.length := by simp only [List.length_cons]; omega
    rwa [hsum]

/-- Once short augmentations have been removed, an actual finite depth
bound forbids *every* reachable free slot, not just the tested orders. -/
theorem slot_no_reachable_free_of_finite_depth {X Y : Type*}
    (R : Set (X × Y)) (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (safe : ∀ x y, f x = .inl y → (x,y) ∈ R)
    (K : ℕ) (hDepth : physicalRepairDepth R ≤ (K : ℝ≥0∞))
    (hNo : ∀ n ≤ K, ∀ y ∈ slotNbr (fun x y => (x,y) ∈ R)
      (slotReach (fun x y => (x,y) ∈ R) f n), ∃ x, g y = .inl x) :
    ∀ n y, y ∈ slotNbr (fun x y => (x,y) ∈ R) (slotReach (fun x y => (x,y) ∈ R) f n) →
      ∃ x, g y = .inl x := by
  classical
  intro n y hy
  by_contra hn
  have hy0 : g y = .inr () := by
    cases h : g y with
    | inl z => exact (hn ⟨z,h⟩).elim
    | inr u => cases u; rfl
  let S (x : X) (y : Y) := (x,y) ∈ R
  obtain ⟨k,_,L,Q,_,_,hF,hStart,hLast,hBack⟩ :=
    reachable_free_slot_yields_path S f g hpair n y hy hy0
  let p := List.ofFn (fun i : Fin (k+1) => (L i,Q i))
  have hP (e : X × Y) (he : e ∈ pathBackward p) : f e.1 = .inl e.2 := by
    rw [show p = List.ofFn _ from rfl,pathBackward_ofFn] at he
    obtain ⟨i,hi⟩ := List.mem_ofFn.1 he
    simpa [← hi] using hBack i
  have hp : IsAlternating S p := by
    refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,fun e he => safe _ _ (hP e he)⟩
    intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 he
    exact hF i
  obtain ⟨q,hq,hqs,hFirst,hEnd,hqB,_⟩ := path_compress S p hp
  have hqLen := (physicalRepairDepth_le_iff _ _).1 hDepth q hq hqs
  have he₁ : pathFirst p = some (L 0) := by simp [p,pathFirst]
  have he₂ : pathLast p = some (Q (Fin.last k)) := by
    unfold pathLast
    rw [List.getLast?_eq_some_getLast hp.1]
    dsimp [p]
    rw [List.getLast_ofFn]
    rfl
  rcases q with _ | ⟨w,tail⟩
  · exact hq.1 rfl
  rw [he₁] at hFirst
  have hs0 : w.1 = L 0 := Option.some.inj hFirst
  have hle : tail.length ≤ K := by exact_mod_cast (show (tail.length : ℝ≥0∞) ≤ K by simpa using hqLen)
  have hb : ∀ e ∈ pathBackward (w :: tail), f e.1 = .inl e.2 :=
    fun e he => hP e (hqB.subset he)
  have hh := slot_path_last_reachable_from S f w tail 0 (Q (Fin.last k))
    hq.2.1 hb (by change f w.1 = _; rw [hs0]; exact hStart) (hEnd.trans he₂)
  obtain ⟨x,hx⟩ := hNo tail.length hle (Q (Fin.last k)) (by simpa using hh)
  rw [hLast] at hx
  contradiction

#print axioms slot_path_last_reachable_from
#print axioms slot_no_reachable_free_of_finite_depth

end InvariantsUniversality.Transport.Frontier


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X : Type*} [MeasurableSpace X]

/-- Floor the actual RN derivative, including the singular target case:
restricting BOTH budgets to the same Borel portion changes neither
the local derivative nor its integer slot budget on that portion. -/
theorem rnDeriv_restrict_both_ae (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D : Set X} (mD : MeasurableSet D) :
    ν.rnDeriv μ =ᵐ[μ.restrict D] (ν.restrict D).rnDeriv (μ.restrict D) := by
  apply Measure.eq_rnDeriv (s := (ν.singularPart μ).restrict D) (Measure.measurable_rnDeriv ν μ)
  · exact (Measure.mutuallySingular_singularPart ν μ).mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  · rw [← restrict_withDensity mD, ← Measure.restrict_add,
      ← Measure.haveLebesgueDecomposition_add ν μ]

theorem integer_floor_restrict_both (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D : Set X} (mD : MeasurableSet D) :
    (μ.restrict D).withDensity (fun x => (⌊(((ν.restrict D).rnDeriv (μ.restrict D)) x).toReal⌋₊ : ℝ≥0∞)) =
      (μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞))).restrict D := by
  rw [restrict_withDensity mD]
  exact withDensity_congr_ae ((rnDeriv_restrict_both_ae μ ν mD).symm.mono fun _ h => congrArg (fun z : ℝ≥0∞ => (⌊z.toReal⌋₊ : ℝ≥0∞)) h)

#print axioms rnDeriv_restrict_both_ae
#print axioms integer_floor_restrict_both

end InvariantsUniversality.Transport.Frontier


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

private theorem orbit_word_fiber_constant {S U : Type*} (p : List ((S × U) × (S × U)))
    (hF : ∀ e ∈ p, e.1.2 = e.2.2)
    (hB : ∀ e ∈ pathBackward p, e.1.2 = e.2.2) :
    ∀ e ∈ p, ∀ z ∈ p, e.1.2 = z.2.2 := by
  induction p with
  | nil => simp
  | cons w p ih =>
    cases p with
    | nil =>
      rintro u hu z hz
      simp only [List.mem_singleton] at hu hz
      subst u z
      exact hF w List.mem_cons_self
    | cons v p =>
      have hjoin : v.1.2 = w.2.2 := hB _ (by rw [pathBackward]; exact List.mem_cons_self)
      have hv : v.1.2 = v.2.2 := hF _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have ht := ih (fun u hu => hF u (List.mem_cons_of_mem _ hu))
        (fun u hu => hB u (by rw [pathBackward]; exact List.mem_cons_of_mem _ hu))
      intro u hu z hz
      rw [List.mem_cons] at hu hz
      rcases hu with rfl|hu <;> rcases hz with rfl|hz
      · exact hF _ List.mem_cons_self
      · exact (hF _ List.mem_cons_self).trans (hjoin.symm.trans (ht v List.mem_cons_self z hz))
      · exact (ht u hu v List.mem_cons_self).trans (hv.symm.trans hjoin)
      · exact ht u hu z hz

/-- The sharp circle action has exactly the prescribed depth; every
shortcut-free list strictly increases in its target ranks. -/
theorem frontierCircle_exact_depth (n : ℕ) (diffuse : Bool) :
    physicalRepairDepth (frontierCircleLegal n diffuse) = (n : ℝ≥0∞) := by
  rw [frontierCircleLegal_eq]
  let H (x y : FrontierCircle) := diffuse = true ∨ x = y
  change physicalRepairDepth (equalRankRelation n H) = _
  apply le_antisymm
  · apply (physicalRepairDepth_le_iff _ _).2
    intro q ha hs
    let r (i : Fin q.length) : Fin (n+1) := (q.get i).2.1
    have hp := (List.pairwise_iff_get.1 ((isShortcutFree_iff_pairwise _ _).1 hs))
    have hR (i : Fin q.length) : r i ≤ (q.get i).1.1 := (ha.2.1 _ (List.get_mem q i)).1
    have hfiber (u : (Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle))
        (hu : u ∈ q) (v : (Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle))
        (hv : v ∈ q) : H u.1.2 v.2.2 := by
      by_cases h : diffuse = true
      · exact Or.inl h
      · exact Or.inr (orbit_word_fiber_constant q
          (fun z hz => (ha.2.1 z hz).2.resolve_left h)
          (fun z hz => (ha.2.2 z hz).2.resolve_left h) u hu v hv)
    have hLt (i j : Fin q.length) (hij : i < j) : r i < r j := by
      by_contra! h
      have h1 : H (q.get i).1.2 (q.get j).2.2 := hfiber _ (List.get_mem q i) _ (List.get_mem q j)
      exact hp i j hij ⟨h.trans (hR i),h1⟩
    have hi : Function.Injective r := (show StrictMono r from hLt).injective
    have hl := Fintype.card_le_of_injective r hi
    simp only [Fintype.card_fin] at hl
    exact_mod_cast (show q.length-1 ≤ n by omega)
  · let b : FrontierCircle := 0
    let w (i : Fin (n+1)) := (((i,b),(i,b)) :
      (Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle))
    let p := List.ofFn w
    have hp : IsAlternating (fun x y => (x,y) ∈ equalRankRelation n H) p := by
      refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩
      · intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.1 he
        exact ⟨le_rfl,Or.inr rfl⟩
      · rw [show p = List.ofFn w from rfl,pathBackward_ofFn]
        intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.1 he
        exact ⟨Nat.le_succ _,Or.inr rfl⟩
    have hs : IsShortcutFree (fun x y => (x,y) ∈ equalRankRelation n H) p := by
      rw [isShortcutFree_iff_pairwise,show p = List.ofFn w from rfl,List.pairwise_ofFn]
      intro i j hij h
      exact (not_le_of_gt hij) h.1
    have he := (physicalRepairDepth_le_iff _ _).1 le_rfl p hp hs
    simpa [p] using he

#print axioms frontierCircle_exact_depth

end InvariantsUniversality.Transport.SharpRepair


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

def fractionalBudgetMasses {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (R : Set (X × Y)) : Set ℝ :=
  {v | ∃ π : Measure (X × Y), IsFiniteMeasure π ∧ π.fst ≤ μ ∧ π.snd ≤ ν ∧
    (∀ᵐ p ∂π, p ∈ R) ∧ π.real univ = v}

theorem mapBudgetMasses_subset_fractional {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) (R : Set (X × Y)) :
    mapBudgetMasses μ ν R ⊆ fractionalBudgetMasses μ ν R := by
  rintro v ⟨A,T,mA,mT,hR,hν,hm⟩
  let π := partialGraphLaw μ A T
  have hGraph : MeasurableEmbedding (fun x : X => (x,T x)) :=
    (measurable_id.prodMk mT).measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
  exact ⟨π,inferInstance,(partialGraphLaw_source μ A mT).trans_le Measure.restrict_le_self,hν,
    (hGraph.ae_map_iff).2 ((ae_restrict_mem mA).mono hR),hm⟩

/-- The unbounded-depth diffuse part needs only order zero: start with
the empty map. Every subplan mass is then dominated by an actual
deterministic feasible mass, with no assumed existence of a maximizer. -/
theorem diffuse_budget_mass_cofinality {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N) (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j)) :
    let R := calibratedOrbitEdge color V E Family
    ∀ v ∈ fractionalBudgetMasses μ ν R, ∃ w ∈ mapBudgetMasses μ ν R, v ≤ w := by
  intro R v hv
  obtain ⟨σ,finσ,hσX,hσY,hσ,hv⟩ := hv
  let _ : IsFiniteMeasure σ := finσ
  let T : X → X := id
  have hπ0 : partialGraphLaw μ ∅ T = 0 := by simp [partialGraphLaw]
  have hCap : (partialGraphLaw μ ∅ T).snd ≤ ν := by
    rw [hπ0,Measure.snd_zero]
    exact Measure.zero_le ν
  obtain ⟨A,U,mA,mU,_,hOK,hν,_,hw,_⟩ :=
    calibrated_diffuse_invariant_against_competitor mAct μ ν hμ mN hN hNμ
      MeasurableSet.empty (T := T) measurable_id mc V oV E mE hE Family hUp
      (by simp) hCap σ hσX hσY hσ 0
  exact ⟨_,⟨A,U,mA,mU,hOK,hν,rfl⟩,by rw [← hv]; simpa [hπ0,Measure.real] using hw⟩

/-- A real common supremum and a common attained maximum follow from
actual cofinal deterministic representatives, not from density or
approximate sampling. -/
theorem cofinal_budget_lub_and_max {A B : Set ℝ} (hAB : A ⊆ B)
    (hC : ∀ v ∈ B, ∃ w ∈ A, v ≤ w) (v : ℝ) :
    (IsLUB A v ↔ IsLUB B v) ∧ (IsGreatest A v ↔ IsGreatest B v) := by
  have hs : upperBounds A = upperBounds B := by
    ext x
    exact ⟨fun ux b hb => let ⟨a,ha,hba⟩ := hC b hb; hba.trans (ux ha),
      fun ux a ha => ux (hAB ha)⟩
  constructor
  · change IsLeast (upperBounds A) v ↔ IsLeast (upperBounds B) v
    rw [hs]
  · constructor
    · intro hv
      exact ⟨hAB hv.1,hs ▸ hv.2⟩
    · intro hv
      obtain ⟨w,hw,hvw⟩ := hC v hv.1
      have he : v = w := le_antisymm hvw (hv.2 (hAB hw))
      exact ⟨he ▸ hw,hs.symm ▸ hv.2⟩

#print axioms mapBudgetMasses_subset_fractional
#print axioms diffuse_budget_mass_cofinality
#print axioms cofinal_budget_lub_and_max

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

/-- Every full Borel transport's success has an exactly equal legal
Borel partial representative. The raw analytic score is not required
to be Borel as a point-set. -/
theorem full_map_success_is_partial_budget {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) {T : X → Y} (mT : Measurable T)
    (hT : μ.map T = ν) {R : Set (X × Y)} (hR : AnalyticSet R) :
    μ.real {x | (x,T x) ∈ R} ∈ mapBudgetMasses μ ν R := by
  let g (x : X) := (x,T x)
  have hg : Measurable g := measurable_id.prodMk mT
  have hEmb : MeasurableEmbedding g := hg.measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
  let ζ := μ.map g
  obtain ⟨B,E,mB,mE,hBR,hRE,hNull⟩ := analytic_borel_core ζ hR
  let A := g ⁻¹' B
  have hA : MeasurableSet A := mB.preimage hg
  have H : ∀ᵐ z ∂ζ, z ∈ R → z ∈ B := by
    apply ae_iff.2
    apply measure_mono_null _ hNull
    intro z hz
    have he : z ∈ R ∧ z ∉ B := not_imp.mp hz
    exact ⟨hRE he.1,he.2⟩
  have H' := hEmb.ae_map_iff.mp H
  have H'' : A =ᵐ[μ] {x | (x,T x) ∈ R} := by
    filter_upwards [H'] with x hx
    exact propext ⟨fun h => hBR h,hx⟩
  refine ⟨A,T,hA,mT,fun _ hx => hBR hx,?_,?_⟩
  · rw [partialGraphLaw_target _ _ mT,← hT]
    exact Measure.map_mono Measure.restrict_le_self mT
  · change (partialGraphLaw μ A T univ).toReal = _
    rw [partialGraphLaw_mass _ _ mT, measure_congr H'']
    rfl

/-- Restore the entire original domain pointwise after the countable
sweep, whose preserved old domain was only μ-conull. On the omitted
null part put exactly the old value; no variation or target changes. -/
theorem restore_partial_domain_exact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {A B : Set X} (_mA : MeasurableSet A) (mB : MeasurableSet B)
    {T U : X → Y} (mT : Measurable T) (mU : Measurable U) (R : Set (X × Y))
    (hT : ∀ x ∈ A, (x,T x) ∈ R) (hU : ∀ x ∈ B, (x,U x) ∈ R)
    (hKeep : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) :
    ∃ F : X → Y, Measurable F ∧ (∀ x ∈ A ∪ B, (x,F x) ∈ R) ∧
      partialGraphLaw μ (A ∪ B) F = partialGraphLaw μ B U := by
  classical
  let F (x : X) := if x ∈ B then U x else T x
  have mF : Measurable F := mU.ite mB mT
  refine ⟨F,mF,?_,?_⟩
  · intro x hx
    by_cases hb : x ∈ B
    · simpa [F,hb] using hU x hb
    · have ha : x ∈ A := hx.resolve_right hb
      simpa [F,hb] using hT x ha
  · have hAeq : A ∪ B =ᵐ[μ] B := by
      filter_upwards [hKeep] with x hx
      apply propext
      exact ⟨fun h => h.elim hx id,Or.inr⟩
    have hEq : partialGraphLaw μ (A ∪ B) F = partialGraphLaw μ B F := by
      unfold partialGraphLaw
      rw [Measure.restrict_congr_set hAeq]
    exact hEq.trans (partialGraphLaw_congr μ mB fun x hx => ite_eq_left hx)

#print axioms full_map_success_is_partial_budget
#print axioms restore_partial_domain_exact

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- At a genuine finite depth bound, the physical path account has no
cutoff loss. Keep the same bank and every individual backward cap. -/
theorem physical_bounded_paths_from_finite_laws {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (π σ : Measure (X × Y)) [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hπX : π.fst ≤ a) (hπY : π.snd ≤ b) (hσX : σ.fst ≤ a) (hσY : σ.snd ≤ b)
    (hπ : ∀ᵐ z ∂π, z ∈ S) (hσ : ∀ᵐ z ∂σ, z ∈ S) (k : ℕ)
    (hDepth : physicalRepairDepth S ≤ (k : ℝ≥0∞)) :
    ∃ C : PhysicalPathBank X Y,
      (∀ n, k < n → C n = 0) ∧
      pathStartLaw C ≤ a - π.fst ∧ pathEndLaw C ≤ b - π.snd ∧ pathBackwardLaw C ≤ π ∧
      (∀ n, ∀ i : Fin n, (C n).map (fun w => (w.1 i.succ,w.2 i.castSucc)) ≤ π) ∧
      (∀ n, ∀ᵐ w ∂C n, IsAlternating (fun x y => (x,y) ∈ S) (rawWord n w) ∧
        IsShortcutFree (fun x y => (x,y) ∈ S) (rawWord n w)) ∧
      pathStartLaw C univ = σ univ - π univ := by
  obtain ⟨C,hMass,hStart,hEnd,hBack,hCut,hAlt,_,_⟩ := physical_sharp_repair_account
    S hS x₀ y₀ σ π a b hσX hσY hπX hπY hσ hπ
  have hEach (n : ℕ) (i : Fin n) :
      (C n).map (fun w => (w.1 i.succ,w.2 i.castSucc)) ≤ π := by
    apply le_trans _ hBack
    rw [pathBackwardLaw]
    refine le_trans ?_ (Measure.le_sum
      (fun j => ∑ i : Fin j, (C j).map (fun w => (w.1 i.succ,w.2 i.castSucc))) n)
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.finsetSum_apply]
    exact Finset.single_le_sum
      (fun j _ => zero_le (a := ((C n).map (fun w => (w.1 j.succ,w.2 j.castSucc))) s))
      (Finset.mem_univ i)
  exact ⟨C,fun n hn => hCut n (hDepth.trans_lt (by exact_mod_cast hn)),
    hStart,hEnd,hBack,hEach,hAlt,hMass⟩

#print axioms physical_bounded_paths_from_finite_laws

end InvariantsUniversality.Transport.SharpRepair


open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

theorem calibrated_diffuse_chart_exact_at_depth {G B X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Measure B) [IsFiniteMeasure η] (J₀ : TransferIso (η.prod (fair ℕ)) μ)
    {ref : B → X} (mRef : Measurable ref) (hRef : ∀ z, ∃ g : G, g • ref z.1 = J₀.toFun z)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (σ : Measure (X × X)) [IsFiniteMeasure σ] (hσX : σ.fst ≤ μ) (hσY : σ.snd ≤ ν)
    (hσ : ∀ᵐ z ∂σ, z ∈ calibratedOrbitEdge color V E Family) (k : ℕ)
    (hd : physicalRepairDepth (calibratedOrbitEdge color V E Family) ≤ (k : ℝ≥0∞))
    (hm : (partialGraphLaw μ A T) univ ≤ σ univ) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A T).real univ ≤ (partialGraphLaw μ A' V').real univ ∧
      (partialGraphLaw μ A' V').real univ = σ.real univ ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  let x₀ : X := Classical.choice ‹Nonempty X›
  let := upgradeStandardBorel X
  let R := calibratedOrbitEdge color V E Family
  have hR : AnalyticSet R := calibratedOrbitEdge_analytic mc oV mE Family mAct
  let π := partialGraphLaw μ A T
  have hπX : π.fst ≤ μ := (partialGraphLaw_source μ A mT).trans_le Measure.restrict_le_self
  have mGraph : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  have mGInj : Function.Injective (fun x : X => (x,T x)) := fun _ _ h => congrArg Prod.fst h
  have hπ : ∀ᵐ z ∂π, z ∈ R :=
    ((mGraph.measurableEmbedding mGInj).ae_map_iff).2
      ((ae_restrict_mem mA).mono oldOK)
  obtain ⟨C,hCut,hS,hL,hBack,hEach,hAlt,hMass⟩ :=
    physical_bounded_paths_from_finite_laws hR x₀ x₀ π σ hπX hT hσX hσY hπ hσ k hd
  have hFwd (n : ℕ) (j : Fin (n+1)) : ∀ᵐ w ∂C n, (w.1 j,w.2 j) ∈ R := by
    filter_upwards [hAlt n] with w hw
    exact hw.1.2.1 _ (List.mem_ofFn.2 ⟨j,rfl⟩)
  obtain ⟨A',V',mA',mV',hSub,hLegal,hTarget,hν,hGain,hVariation⟩ :=
    calibrated_diffuse_realize_physical_cutoff mAct μ ν η J₀ mRef hRef mA mT mc V oV E mE hE
      Family hUp oldOK hT C k hCut hS hL hBack hEach hFwd
  have hReal : (pathStartLaw C).real univ = σ.real univ - π.real univ := by
    change (pathStartLaw C univ).toReal = _
    rw [hMass,ENNReal.toReal_sub_of_le hm (measure_ne_top σ _)]
    rfl
  have hEq : (partialGraphLaw μ A' V').real univ = σ.real univ := by
    rw [hGain,hReal]
    change π.real univ + (σ.real univ - π.real univ) = σ.real univ
    ring
  have hMono : π.real univ ≤ (partialGraphLaw μ A' V').real univ := by
    rw [hEq]
    exact ENNReal.toReal_mono (measure_ne_top σ _) hm
  exact ⟨A',V',mA',mV',hSub,hLegal,hν,hMono,hEq,hVariation⟩

#print axioms calibrated_diffuse_chart_exact_at_depth

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

theorem exists_total_conull_diffuse_chart {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N) (hpos : 0 < μ univ) :
    ∃ Q : LocalSpatialChart G X μ univ, Nonempty Q.base ∧ (∀ᵐ x ∂μ, x ∈ Q.carrier) := by
  classical
  obtain ⟨F,hF,hsub,hd,hFull⟩ := borel_action_spatial_charts_finite_invariant mAct μ hμ
    mN hN isOpen_univ (mem_univ (1 : G))
  let _c : Countable F := hF.to_subtype
  obtain ⟨Q,_,hQ⟩ := assemble_disjoint_local_spatial_charts μ (fun j : F => j.val)
    (fun i j h => hd i.property j.property (fun e => h (Subtype.ext e)))
    (fun j => (hsub _ j.property).2.2)
  have hBoth : (⋃ j : F, j.val.carrier) = (⋃ j ∈ F, j.carrier) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.val,j.property,hj⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨⟨j,hj⟩,hx⟩
  have hConull : ∀ᵐ x ∂μ, x ∈ Q.carrier := by
    have aeH : ∀ᵐ x ∂μ, x ∉ N \ (⋃ j ∈ F, j.carrier) := by
      exact ae_iff.2 (show μ {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = 0 by
        rw [show {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = (N \ ⋃ j ∈ F, j.carrier) by
          ext x
          simp only [mem_ofPred_eq,not_not]]
        exact hFull)
    filter_upwards [hNμ,aeH] with x hx hxc
    rw [hQ,hBoth]
    by_contra h
    exact hxc ⟨hx,h⟩
  have hNon : Q.carrier.Nonempty := by
    by_contra h
    have he : Q.carrier = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hh := hConull
    rw [he,ae_iff] at hh
    exact (ne_of_gt hpos) (by simpa using hh)
  obtain ⟨y,hy⟩ := hNon
  obtain ⟨w,_⟩ := Q.equiv.surjective ⟨y,hy⟩
  let _nb : Nonempty Q.base := ⟨w.1⟩
  let _std : StandardBorelSpace Q.base := Q.measurableBase.standardBorel
  exact ⟨Q,_nb,hConull⟩

theorem calibrated_diffuse_invariant_exact_at_depth {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (σ : Measure (X × X)) [IsFiniteMeasure σ] (hσX : σ.fst ≤ μ) (hσY : σ.snd ≤ ν)
    (hσ : ∀ᵐ z ∂σ, z ∈ calibratedOrbitEdge color V E Family) (k : ℕ)
    (hd : physicalRepairDepth (calibratedOrbitEdge color V E Family) ≤ (k : ℝ≥0∞))
    (hm : (partialGraphLaw μ A T) univ ≤ σ univ) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A T).real univ ≤ (partialGraphLaw μ A' V').real univ ∧
      (partialGraphLaw μ A' V').real univ = σ.real univ ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  by_cases zero : μ univ = 0
  · have hz : σ univ = 0 := bot_unique (by
      calc
        σ univ = σ.fst univ := by simp [Measure.fst,Measure.map_apply measurable_fst]
        _ ≤ μ univ := hσX _
        _ = 0 := zero)
    have he : (partialGraphLaw μ A T).real univ = σ.real univ := by
      change ((partialGraphLaw μ A T) univ).toReal = (σ univ).toReal
      rw [hz] at hm ⊢
      rw [bot_unique hm]
      rfl
    exact ⟨A,T,mA,mT,Subset.rfl,oldOK,hT,le_rfl,he,by simp [SignedMeasure.totalVariation_zero,Measure.real]⟩
  have hpos : 0 < μ univ := bot_lt_iff_ne_bot.mpr zero
  obtain ⟨Q,hBase,hConull⟩ := exists_total_conull_diffuse_chart mAct μ hμ mN hN hNμ hpos
  let _nb : Nonempty Q.base := hBase
  let _std : StandardBorelSpace Q.base := Q.measurableBase.standardBorel
  obtain ⟨η,hη,J,hJ⟩ := local_spatial_chart_as_transferIso μ Q hConull
  let _fin : IsFiniteMeasure η := hη
  have hRef (z : Q.base × Stream) : ∃ g : G, g • z.1.val = J.toFun z := by
    obtain ⟨g,_,hg⟩ := Q.localOrbit z
    exact ⟨g,(hJ z).trans hg |>.symm⟩
  exact calibrated_diffuse_chart_exact_at_depth mAct μ ν η J measurable_subtype_coe hRef
    mA mT mc V oV E mE hE Family hUp oldOK hT σ hσX hσY hσ k hd hm

#print axioms exists_total_conull_diffuse_chart
#print axioms calibrated_diffuse_invariant_exact_at_depth

end InvariantsUniversality.Transport.Transfer


open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Frontier
open InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem physical_countable_slot_frontier_with_depth [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Allowed : X → Y → Prop) (K : ℕ)
    (T : ℕ → X → Y) (D : ℕ → Set X) (hT : ∀ i, MeasurableEmbedding (T i))
    (hD : ∀ i, MeasurableSet (D i))
    (hLaw : ∀ i, (μ.restrict (D i)).map (T i) = ν.restrict (T i '' D i))
    (hAllowed : ∀ x y, Allowed x y ↔ ∃ i, x ∈ D i ∧ T i x = y)
    (bank : ℕ → SlotPathType μ ν Allowed K) (complete : SlotPathBankComplete bank)
    (seed : SlotMatchState μ ν Allowed) :
    ∃ M : SlotMatchState μ ν Allowed,
      seed.mass ≤ M.mass ∧
      (∀ᵐ x ∂μ, (∃ y, seed.left x = .inl y) → ∃ y, M.left x = .inl y) ∧
      ((slotGraph μ M.left).toSignedMeasure-(slotGraph μ seed.left).toSignedMeasure).totalVariation.real univ
        ≤ (2*(K : ℝ)+1)*(M.mass-seed.mass) ∧
      ∀ (π : Measure (X × Y)) [IsFiniteMeasure π],
        (∀ᵐ p ∂π, Allowed p.1 p.2) → π.map Prod.fst ≤ μ → π.map Prod.snd ≤ ν →
        ((π.real univ-M.mass)*((K : ℝ)+1) ≤ M.mass) ∧
        (physicalRepairDepth {p : X × Y | Allowed p.1 p.2} ≤ (K : ℝ≥0∞) →
          π.real univ ≤ M.mass) := by
  classical
  let S := runPhysicalSlotSweep bank seed
  let f (n : ℕ) := (S n).left
  let g (n : ℕ) := (S n).right
  have hSM (n : ℕ) : SlotStep (bank (slotSweepType n)) (S n) (S (n+1)) := runPhysicalSlotSweep_step bank seed n
  have hf (n : ℕ) : Measurable (f n) := (S n).leftM
  have hg (n : ℕ) : Measurable (g n) := (S n).rightM
  have hfs (n : ℕ) : MeasurableSet {x | f (n+1) x ≠ f n x} := (measurableSet_eq_fun (hf (n+1)) (hf n)).compl
  have hgs (n : ℕ) : MeasurableSet {y | g (n+1) y ≠ g n y} := (measurableSet_eq_fun (hg (n+1)) (hg n)).compl
  have hfCap (n : ℕ) := (slotGraph_target_cap_iff μ ν (f n) (hf n)).mp (S n).leftCap
  have hgCap (n : ℕ) := (slotGraph_target_cap_iff ν μ (g n) (hg n)).mp (S n).rightCap
  have hMass (n : ℕ) : (S n).mass ≤ μ.real univ := slotGraph_real_mass_le μ (f n) (hf n)
  have hsL := sum_changed_regions_le_gain μ (fun n => {x | f (n+1) x ≠ f n x})
    (fun n => (S n).mass) (μ.real univ) ((K : ℝ)+1) hMass (by positivity) (fun n => (hSM n).leftChange)
  have hsR := sum_changed_regions_le_gain ν (fun n => {y | g (n+1) y ≠ g n y})
    (fun n => (S n).mass) (μ.real univ) ((K : ℝ)+1) hMass (by positivity) (fun n => (hSM n).rightChange)
  obtain ⟨F,G,hF,hG,hPair,hFa,hGa,hFC,hGC⟩ := stable_sweep_partial_bijection μ ν f g hf hg hfs hgs
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsL) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsR)
    (fun n => (S n).reciprocal) hfCap hgCap
  have hAEsafe : ∀ᵐ x ∂μ, ∀ y, F x = .inl y → Allowed x y :=
    stable_sweep_retains_pointwise_tests μ f F (fun x r => ∀ y, r = .inl y → Allowed x y) hFa
      (fun n => Eventually.of_forall (S n).safe)
  obtain ⟨U₀,hU₀,hU₀ae,hU₀good⟩ := measurable_conull_subpredicate μ _ (hFa.and hAEsafe)
  obtain ⟨V₀,hV₀,hV₀ae,hV₀good⟩ := measurable_conull_subpredicate ν _ hGa
  obtain ⟨U,V,hU,hV,hUae,hVae,hUU₀,hVV₀,hinv⟩ :=
    countable_edge_charts_conull_core μ ν T D hT hD hLaw U₀ V₀ hU₀ hV₀ hU₀ae hV₀ae
  let F' := trimSlots U V F
  let G' := trimSlots V U G
  have hFm : Measurable F' := measurable_trimSlots U V F hU hV hF
  have hGm : Measurable G' := measurable_trimSlots V U G hV hU hG
  have hF' : F' =ᵐ[μ] F := ae_trimSlots_eq μ ν U V F hV hUae hVae hFC
  have hG' : G' =ᵐ[ν] G := ae_trimSlots_eq ν μ V U G hU hVae hUae hGC
  have hFa' : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = F' x := by
    filter_upwards [hFa,hF'] with x hx he
    exact hx.mono fun _ h => h.trans he.symm
  have hGa' : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, g n y = G' y := by
    filter_upwards [hGa,hG'] with y hy he
    exact hy.mono fun _ h => h.trans he.symm
  have hPair' (x : X) (y : Y) : F' x = .inl y ↔ G' y = .inl x := by
    dsimp only [F',G']
    rw [trimSlots_inl,trimSlots_inl]
    exact ⟨fun ⟨hx,hy,h⟩ => ⟨hy,hx,(hPair x y).mp h⟩, fun ⟨hy,hx,h⟩ => ⟨hx,hy,(hPair x y).mpr h⟩⟩
  have hSaf' (x : X) (y : Y) (h : F' x = .inl y) : Allowed x y := by
    obtain ⟨hxu,_,hh⟩ := (trimSlots_inl U V F x y).mp h
    exact (hU₀good x (hUU₀ hxu)).2 y hh
  have hFC' (W : Set Y) (hW : MeasurableSet W) : μ (F' ⁻¹' (Sum.inl '' W)) ≤ ν W :=
    stable_sweep_preserves_test_cap μ f F' hf hFm hFa' _ hW.inl_image _ (fun n => hfCap n W hW)
  have hGC' (W : Set X) (hW : MeasurableSet W) : ν (G' ⁻¹' (Sum.inl '' W)) ≤ μ W :=
    stable_sweep_preserves_test_cap ν g G' hg hGm hGa' _ hW.inl_image _ (fun n => hgCap n W hW)
  let M : SlotMatchState μ ν Allowed :=
    ⟨F',G',hFm,hGm,hPair',hSaf',(slotGraph_target_cap_iff μ ν F' hFm).mpr hFC',
      (slotGraph_target_cap_iff ν μ G' hGm).mpr hGC'⟩
  have hDom : ∀ᵐ x ∂μ, (∃ y, seed.left x = .inl y) → ∃ y, M.left x = .inl y := by
    filter_upwards [hFa'] with x hx hseed
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    have hp : ∃ y, f n x = .inl y := Nat.rec hseed (fun m h => (hSM m).expands x h) n
    obtain ⟨y,hy⟩ := hp
    exact ⟨y,(hn n le_rfl).symm.trans hy⟩
  have hLe : seed.mass ≤ M.mass := by
    change (slotGraph μ seed.left).real univ ≤ (slotGraph μ F').real univ
    rw [slotGraph_real_mass μ seed.left seed.leftM,slotGraph_real_mass μ F' hFm]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hDom] with x hx he
    obtain ⟨y,_,hy⟩ := he
    obtain ⟨z,hz⟩ := hx ⟨y,hy.symm⟩
    exact ⟨z,mem_univ _,hz.symm⟩
  have hPrice := stable_sweep_graph_price μ f F' hf hFm hfs
    (fun n => (hSM n).expands) hFa' (2*(K : ℝ)+1) (by positivity) (fun n => (hSM n).price)
  refine ⟨M,hLe,hDom,hPrice,?_⟩
  intro π _ hπ hπX hπY
  let Arel (x : X) (y : Y) := x ∈ U ∧ y ∈ V ∧ Allowed x y
  have hπU : ∀ᵐ p ∂π, p.1 ∈ U :=
    ae_of_ae_map measurable_fst.aemeasurable (hUae.filter_mono (Measure.absolutelyContinuous_of_le hπX).ae_le)
  have hπV : ∀ᵐ p ∂π, p.2 ∈ V :=
    ae_of_ae_map measurable_snd.aemeasurable (hVae.filter_mono (Measure.absolutelyContinuous_of_le hπY).ae_le)
  have hπr : ∀ᵐ p ∂π, Arel p.1 p.2 := hπU.and (hπV.and hπ)
  have hBR (A : Set X) (hA : MeasurableSet A) : MeasurableSet (slotNbr Arel A) := by
    have he : slotNbr Arel A = V ∩ slotNbr Allowed (A ∩ U) := by
      ext y
      constructor
      · rintro ⟨x,hx,hu,hv,hxy⟩
        exact ⟨hv,x,⟨hx,hu⟩,hxy⟩
      · rintro ⟨hv,x,⟨hx,hu⟩,hxy⟩
        exact ⟨x,hx,hu,hv,hxy⟩
    rw [he]
    exact hV.inter (measurableSet_slotNbr_of_countable_embeddings Allowed T D hT hD hAllowed (A ∩ U) (hA.inter hU))
  have hNo (n : ℕ) (hn : n ≤ K) (y : Y) (hy : y ∈ slotNbr Arel (slotReach Arel F' n)) : ∃ x, G' y = .inl x := by
    by_contra hno
    have hy0 : G' y = .inr () := by
      cases h : G' y with
      | inl z => exact False.elim (hno ⟨z,h⟩)
      | inr u => cases u; rfl
    obtain ⟨k,hkn,L,Q,hLi,hQi,hforward,h0,hLast,hBack⟩ :=
      reachable_free_slot_yields_path Arel F' G' hPair' n y hy hy0
    have hBackward (i : Fin k) : Allowed (L i.succ) (Q i.castSucc) := hSaf' _ _ (hBack i)
    obtain ⟨t,he,x,hx,hL,hQ⟩ := complete k (hkn.trans hn) L Q hLi hQi
      (fun i => (hforward i).2.2) hBackward
    subst k
    simp only [Fin.cast_eq_self] at hL hQ
    have hLu (i : Fin ((bank t).order+1)) : L i ∈ U := (hforward i).1
    have hQv (i : Fin ((bank t).order+1)) : Q i ∈ V := (hforward i).2.1
    have hStableL (i : Fin ((bank t).order+1)) : ∀ᶠ n' in atTop, f n' (L i) = F' (L i) := by
      have hS := (hU₀good (L i) (hUU₀ (hLu i))).1
      -- Every original partner of a point of the invariant core lies in
      -- its opposite core. Thus this point is not changed by trimming.
      have heq : F' (L i) = F (L i) := by
        rcases h : F (L i) with z | u
        · have hLeg := (hU₀good (L i) (hUU₀ (hLu i))).2 z h
          obtain ⟨j,hj,rfl⟩ := (hAllowed _ _).mp hLeg
          exact (trimSlots_inl _ _ F _ _).mpr ⟨hLu i,(hinv j _ hj).mp (hLu i),h⟩
        · cases u
          change (if L i ∈ U ∧ F (L i) ∈ Sum.inl '' V then F (L i) else Sum.inr ()) = _
          simp [h]
      exact hS.mono fun _ h => h.trans heq.symm
    have hStableQ (i : Fin ((bank t).order+1)) : ∀ᶠ n' in atTop, g n' (Q i) = G' (Q i) := by
      have hS := hV₀good (Q i) (hVV₀ (hQv i))
      have heq : G' (Q i) = G (Q i) := by
        rcases h : G (Q i) with z | u
        · have hz : F z = .inl (Q i) := (hPair z (Q i)).mpr h
          -- A reciprocally occupied target in the core cannot have a
          -- source outside it: eventual partners at both good vertices
          -- give the allowed edge from the actual finite stage.
          obtain ⟨j,hj⟩ := eventually_atTop.mp hS
          have hLeg := (S j).safe z (Q i) ((S j).reciprocal z _ |>.mpr ((hj j le_rfl).trans h))
          obtain ⟨a,ha,haa⟩ := (hAllowed _ _).mp hLeg
          have ha' : T a z ∈ V := haa.symm ▸ hQv i
          have hzu : z ∈ U := (hinv a z ha).mpr ha'
          exact (trimSlots_inl _ _ G _ _).mpr ⟨hQv i,hzu,h⟩
        · cases u
          change (if Q i ∈ V ∧ G (Q i) ∈ Sum.inl '' U then G (Q i) else Sum.inr ()) = _
          simp [h]
      exact hS.mono fun _ h => h.trans heq.symm
    have hAll : ∀ᶠ s in atTop, (∀ i, f s (L i) = F' (L i)) ∧ (∀ i, g s (Q i) = G' (Q i)) :=
      (eventually_all.mpr hStableL).and (eventually_all.mpr hStableQ)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hAll
    obtain ⟨j,hj,ht⟩ := slotSweepType_fair t N
    have hsel : x ∈ (bank t).starts (S j) := by
      obtain ⟨hL',hQ'⟩ := hN j hj
      refine ⟨hx,?_,?_,?_⟩
      · change f j ((bank t).L 0 x) = .inr ()
        rw [hL,hL',h0]
      · change g j ((bank t).R (Fin.last (bank t).order) x) = .inr ()
        rw [hQ,hQ',hLast]
      · intro i
        change f j ((bank t).L i.succ x) = .inl ((bank t).R i.castSucc x)
        rw [hL,hQ,hL',hBack]
    have hnow := hSM j
    rw [ht] at hnow
    have hfilling := hnow.fills x hsel 0
    change f (j+1) ((bank t).L 0 x) = .inl ((bank t).R 0 x) at hfilling
    rw [hL,hQ,(hN (j+1) (hj.trans (Nat.le_succ j))).1,h0] at hfilling
    contradiction
  have hBound := alternating_cut_bound_of_no_reachable_free_slot K Arel F' G' μ ν π hFm hBR hπr hπX hπY hPair' hFC' hGC' hNo
  have he : F' ⁻¹' (Sum.inl '' (univ : Set Y)) = (slotReach Arel F' 0)ᶜ := by
    ext x
    cases h : F' x with
    | inl z =>
      constructor
      · intro _
        change F' x ≠ .inr ()
        rw [h]
        exact Sum.inl_ne_inr
      · exact fun _ => ⟨z,mem_univ _,h.symm⟩
    | inr u =>
      cases u
      constructor
      · rintro ⟨z,_,hz⟩
        rw [h] at hz
        contradiction
      · intro hz
        exact (hz h).elim
  have hm : M.mass = μ.real univ - μ.real (slotReach Arel F' 0) := by
    change (slotGraph μ F').real univ = _
    rw [slotGraph_real_mass μ F' hFm,he,measureReal_compl (measurableSet_slotReach Arel F' hFm hBR 0)]
  refine ⟨by simpa only [hm] using hBound, ?_⟩
  intro hDepth
  have hD : physicalRepairDepth {p : X × Y | Arel p.1 p.2} ≤ (K : ℝ≥0∞) := by
    exact (physicalRepairDepth_active_pullback {p : X × Y | Allowed p.1 p.2}
      (id : X → X) (id : Y → Y) U V).trans hDepth
  have hSafeR (x : X) (y : Y) (h : F' x = .inl y) : Arel x y := by
    obtain ⟨hx,hy,_⟩ := (trimSlots_inl U V F x y).mp h
    exact ⟨hx,hy,hSaf' x y h⟩
  have hAll := slot_no_reachable_free_of_finite_depth {p : X × Y | Arel p.1 p.2}
    F' G' hPair' hSafeR K hD hNo
  have H (n : ℕ) : (π.real univ - M.mass) * ((n : ℝ)+1) ≤ M.mass := by
    have hn := alternating_cut_bound_of_no_reachable_free_slot n Arel F' G' μ ν π hFm hBR
      hπr hπX hπY hPair' hFC' hGC' (fun j _ y hy => hAll j y hy)
    simpa only [hm] using hn
  by_contra! h
  have hp : 0 < π.real univ - M.mass := sub_pos.2 h
  obtain ⟨n,hn⟩ := exists_nat_gt (M.mass / (π.real univ-M.mass))
  have hn' : M.mass < (n : ℝ) * (π.real univ-M.mass) := (div_lt_iff₀ hp).mp hn
  linarith [H n]


#print axioms physical_countable_slot_frontier_with_depth

end InvariantsUniversality.Transport.Frontier


open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier
open InvariantsUniversality.Transport.SharpRepair

variable {Γ X : Type*} [Group Γ] [Countable Γ] [MulAction Γ X]
    [MeasurableSpace X]

theorem countable_pmp_action_deterministic_frontier_with_depth [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hD : ∀ a, MeasurableSet (D a))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν) (K : ℕ) :
    let f₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    ∃ F : X → X ⊕ Unit, Measurable F ∧
      (∀ x y, F x = .inl y → ∃ a : Γ, x ∈ D a ∧ a • x = y) ∧
      (∀ U : Set X, MeasurableSet U → μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ y, F x = .inl y) ∧
      (slotGraph μ f₀).real univ ≤ (slotGraph μ F).real univ ∧
      ((slotGraph μ F).toSignedMeasure-(slotGraph μ f₀).toSignedMeasure).totalVariation.real univ
        ≤ (2*(K : ℝ)+1)*((slotGraph μ F).real univ-(slotGraph μ f₀).real univ) ∧
      ∀ (π : Measure (X × X)) [IsFiniteMeasure π],
        (∀ᵐ p ∂π, ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2) →
        π.map Prod.fst ≤ μ →
        π.map Prod.snd ≤ μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞)) →
        ((π.real univ-(slotGraph μ F).real univ)*((K : ℝ)+1) ≤ (slotGraph μ F).real univ) ∧
        (physicalRepairDepth {p : X × X | ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2} ≤ (K : ℝ≥0∞) →
          π.real univ ≤ (slotGraph μ F).real univ) := by
  classical
  let f₀ : X → X ⊕ Unit := fun x => if x ∈ A then .inl (T x) else .inr ()
  let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
  let τ := integerSlotMeasure μ r
  let _ : IsFiniteMeasure τ := rnDeriv_floor_slot_finite μ ν
  have hr : Measurable r := measurable_rnDeriv_floor μ ν
  let D' (a : Γ × ℕ) : Set X := D a.1 ∩ {x | a.2 < r (a.1 • x)}
  have hD' (a : Γ × ℕ) : MeasurableSet (D' a) :=
    (hD a.1).inter (measurableSet_lt measurable_const (hr.comp (hm a.1)))
  let _ : Encodable Γ := Encodable.ofCountable Γ
  let enum (n : ℕ) : Γ := (Encodable.decode (α := Γ) n).getD 1
  have hEnum (a : Γ) : enum (Encodable.encode a) = a := by simp [enum,Encodable.encodek]
  obtain ⟨f,g,hf,hg,hpair,hsafe,hcover,hfc,hgc⟩ :=
    countable_translator_map_initial_slots μ ν A hA T hT (fun i x => enum i • x)
      (fun i => orbitTranslator_measurableEmbedding hm (enum i)) (fun i => hp (enum i))
      (fun x hx => by
        obtain ⟨a,_,ha⟩ := hSafe x hx
        exact ⟨Encodable.encode a,by rw [hEnum,ha]⟩) hCap
  obtain ⟨BX,hBX,hSepX⟩ := countablySeparated_prefix_family X
  obtain ⟨BY,hBY,hSepY⟩ := countablySeparated_prefix_family (X × ℕ)
  obtain ⟨bank,hbank⟩ := exists_complete_orbit_slot_bank μ r D' hD' (fun _ _ hx => hx.2)
    hm hp BX BY hBX hBY hSepX hSepY K
  let E (v : Γ × ℕ) (x : X) := (v.1 • x,v.2)
  let charts (n : ℕ) : Γ × ℕ := Prod.map enum id n.unpair
  have hChart (a : Γ) (j : ℕ) : charts (Nat.pair (Encodable.encode a) j) = (a,j) := by
    simp [charts,Nat.unpair_pair,hEnum]
  let _ : MeasurableEq (X ⊕ Unit) := slotSumUnitMeasurableEq X
  let _ : MeasurableEq ((X × ℕ) ⊕ Unit) := slotSumUnitMeasurableEq (X × ℕ)
  let seed : SlotMatchState μ τ (orbitSlotAllowed D') := ⟨f,g,hf,hg,hpair,by
    intro x y hxy
    obtain ⟨hx,hy,hj⟩ := hsafe x y hxy
    obtain ⟨a,ha,hx'⟩ := hSafe x hx
    have he := hx'.trans hy.symm
    exact ⟨a,⟨ha,show y.2 < r (a • x) by rwa [he]⟩,he⟩,
    (slotGraph_target_cap_iff μ τ f hf).mpr hfc,(slotGraph_target_cap_iff τ μ g hg).mpr hgc⟩
  obtain ⟨M,hM,hGrow,hPrice,hVal⟩ := physical_countable_slot_frontier_with_depth μ τ (orbitSlotAllowed D') K
    (fun n => E (charts n)) (fun n => D' (charts n))
    (fun n => (orbitTranslator_measurableEmbedding hm (charts n).1).prodMk_right (charts n).2)
    (fun n => hD' (charts n))
    (fun n => (integerSlotMeasure_local_image μ r (fun x => (charts n).1 • x)
      (orbitTranslator_measurableEmbedding hm (charts n).1) (hp (charts n).1) (charts n).2
      (D' (charts n)) (hD' (charts n)) (fun _ hx => hx.2)).symm)
    (by
      intro x y
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨Nat.pair (Encodable.encode a) y.2,by rw [hChart]; exact ha,
          by rw [hChart]; exact Prod.ext h rfl⟩
      · rintro ⟨n,hn,he⟩
        have hi : (charts n).2 = y.2 := congrArg Prod.snd he
        have ha : x ∈ D' ((charts n).1,y.2) := hi ▸ hn
        exact ⟨(charts n).1,ha,congrArg Prod.fst he⟩)
    bank hbank seed
  let F := forgetSlotValue ∘ M.left
  have hF : Measurable F := forgetSlotValue_measurable.comp M.leftM
  have hEq : forgetSlotValue ∘ f =ᵐ[μ] f₀ := by
    filter_upwards [hcover] with x hx
    by_cases ha : x ∈ A
    · obtain ⟨j,hj⟩ := hx ha
      change forgetSlotValue (f x) = _
      simp [hj,f₀,ha,forgetSlotValue]
    · cases h : f x with
      | inl z => exact False.elim (ha (hsafe x z h).1)
      | inr u => cases u; simp [f₀,ha,comp_apply,h,forgetSlotValue]
  have hGm : (slotGraph μ F).real univ = M.mass := by
    dsimp only [F]
    rw [slotGraph_forgetSlotValue μ M.left M.leftM]
    exact map_measureReal_apply (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd)) MeasurableSet.univ
  have hseedEq : slotGraph μ f₀ =
      (slotGraph μ f).map (fun p => (p.1,forgetSlotValue p.2)) := by
    rw [← slotGraph_forgetSlotValue μ f hf]
    exact (slotGraph_congr μ f₀ _ hEq).symm
  have hSeedM : (slotGraph μ f₀).real univ = seed.mass := by
    rw [hseedEq]
    exact map_measureReal_apply (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd)) MeasurableSet.univ
  refine ⟨F,hF,?_,?_,?_,by rwa [hGm,hSeedM],?_,?_⟩
  · intro x y he
    cases h : M.left x with
    | inl z =>
      change forgetSlotValue (M.left x) = .inl y at he
      rw [h] at he
      have hz : z.1 = y := Sum.inl.inj he
      obtain ⟨a,ha,he'⟩ := M.safe x z h
      exact ⟨a,ha.1,he'.trans hz⟩
    | inr u =>
      change forgetSlotValue (M.left x) = .inl y at he
      rw [h] at he
      contradiction
  · intro U hU
    have hc := (slotGraph_target_cap_iff μ τ M.left M.leftM).mp M.leftCap (Prod.fst ⁻¹' U) (measurable_fst hU)
    change μ ((forgetSlotValue ∘ M.left) ⁻¹' (Sum.inl '' U)) ≤ ν U
    rw [preimage_comp,forgetSlotValue_preimage]
    exact hc.trans (by
      rw [← Measure.map_apply measurable_fst hU,integerSlotMeasure_project μ r hr]
      exact rnDeriv_floor_capacity_le μ ν U)
  · filter_upwards [hcover,hGrow] with x hx hGrow' ha
    obtain ⟨j,hj⟩ := hx ha
    obtain ⟨z,hz⟩ := hGrow' ⟨_,hj⟩
    exact ⟨z.1,by change forgetSlotValue (M.left x) = _; rw [hz]; rfl⟩
  · rw [hGm,hSeedM]
    have hMEq : slotGraph μ F =
        (slotGraph μ M.left).map (fun p => (p.1,forgetSlotValue p.2)) :=
      slotGraph_forgetSlotValue μ M.left M.leftM
    rw [Measure.toSignedMeasure_congr hseedEq,Measure.toSignedMeasure_congr hMEq]
    exact (slot_graph_projection_contracts_full_variation (slotGraph μ M.left) (slotGraph μ f) _
      (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd))).trans hPrice
  · intro π _ hπ hπμ hπν
    obtain ⟨κ,hκ,hProj,hκμ,hκτ,hκsafe⟩ :=
      integer_slot_lift_supported μ μ π r hr (fun x y => ∃ a : Γ, x ∈ D a ∧ a • x = y) hπ hπμ hπν
    have hR : ∀ᵐ z ∂κ, orbitSlotAllowed D' z.1 z.2 := by
      filter_upwards [hκsafe] with z hz
      obtain ⟨⟨a,ha,he⟩,hj⟩ := hz
      exact ⟨a,⟨ha,show z.2.2 < r (a • z.1) by rwa [he]⟩,he⟩
    have hκm : κ.real univ = π.real univ := by
      have hh : Measurable (fun p : X × (X × ℕ) => (p.1,p.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h := congrArg (fun η : Measure (X × X) => η.real univ) hProj
      rwa [map_measureReal_apply hh MeasurableSet.univ,preimage_univ] at h
    rw [hGm,← hκm]
    refine ⟨(hVal κ hR hκμ hκτ).1, ?_⟩
    intro hDepth
    apply (hVal κ hR hκμ hκτ).2
    let S : Set (X × X) := {p | ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2}
    let B : Set (X × ℕ) := {y | y.2 < r y.1}
    have hE : {p : X × (X × ℕ) | orbitSlotAllowed D' p.1 p.2} =
        {p : X × (X × ℕ) | p.1 ∈ univ ∧ p.2 ∈ B ∧ (p.1,p.2.1) ∈ S} := by
      ext p
      constructor
      · rintro ⟨a,⟨hd,hr⟩,he⟩
        exact ⟨mem_univ _,by change p.2.2 < r p.2.1; rwa [← he],⟨a,hd,he⟩⟩
      · rintro ⟨_,hr,⟨a,hd,he⟩⟩
        exact ⟨a,⟨hd,by change p.2.2 < r (a • p.1); rwa [he]⟩,he⟩
    rw [hE]
    exact (physicalRepairDepth_active_pullback S (id : X → X) Prod.fst univ B).trans hDepth

#print axioms countable_pmp_action_deterministic_frontier_with_depth

end InvariantsUniversality.Transport.Frontier

open Set Filter MeasureTheory
open scoped ENNReal
namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.SharpRepair

variable {X : Type*} [MeasurableSpace X]
theorem printed_countable_slots_with_depth_physical
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G X] [StandardBorelSpace X] [Nonempty X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable (fun p : G × X => p.1 • p.2))
    (hp : ∀ a : G, μ.map (fun x : X => a • x) = μ)
    (c : X → ℕ) (hc : Measurable c) (W : ℕ → ℕ → Set G) (hW : ∀ i j, IsOpen (W i j))
    (B : Set (X × X)) (hB : MeasurableSet B)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, printedCountableOrbitAllowed c W B x (T x))
    (hCap : (partialGraphLaw (μ.restrict (countableOrbitSet (G := G))) A T).snd ≤
      ν.restrict (countableOrbitSet (G := G)))
    (K : ℕ) :
    let D := countableOrbitSet (G := G) (X := X)
    let μC := μ.restrict D
    let νC := ν.restrict D
    (partialGraphLaw μC A T).snd ≤
      μC.withDensity (fun x => (⌊(νC.rnDeriv μC x).toReal⌋₊ : ℝ≥0∞)) ∧
    ∃ (A' : Set X) (U : X → X), MeasurableSet A' ∧ Measurable U ∧
      (∀ x ∈ A', printedCountableOrbitAllowed c W B x (U x)) ∧
      (partialGraphLaw μC A' U).snd ≤ νC ∧
      (∀ᵐ x ∂μC, x ∈ A → x ∈ A') ∧
      (partialGraphLaw μC A T).real univ ≤ (partialGraphLaw μC A' U).real univ ∧
      lawVariation (partialGraphLaw μC A' U) (partialGraphLaw μC A T) ≤
        (2*(K : ℝ)+1) * ((partialGraphLaw μC A' U).real univ-(partialGraphLaw μC A T).real univ) ∧
      ∀ (σ : Measure (X × X)) [IsFiniteMeasure σ],
        (∀ᵐ p ∂σ, printedCountableOrbitAllowed c W B p.1 p.2) → σ.fst ≤ μC →
        σ.snd ≤ (μC.withDensity (fun x => (⌊(νC.rnDeriv μC x).toReal⌋₊ : ℝ≥0∞))) →
        ((σ.real univ-(partialGraphLaw μC A' U).real univ)*((K : ℝ)+1) ≤
          (partialGraphLaw μC A' U).real univ) ∧
        (physicalRepairDepth {p : X × X | printedCountableOrbitAllowed c W B p.1 p.2} ≤ (K : ℝ≥0∞) →
          σ.real univ ≤ (partialGraphLaw μC A' U).real univ) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let D := countableOrbitSet (G := G) (X := X)
  let μC := μ.restrict D
  let νC := ν.restrict D
  simp only
  have hC : MeasurableSet D := measurableSet_countableOrbitSet hm
  obtain ⟨Γ,_,_,φ,hφ⟩ := dense_countable_translator_hom (G := G)
  let _ : MulAction Γ X := MulAction.compHom X φ
  let DΓ (a : Γ) : Set X :=
    D ∩ {x | (x,(φ a) • x) ∈ B} ∩ {x | φ a ∈ W (c x) (c ((φ a) • x))}
  have hmΓ (a : Γ) : Measurable (fun x : X => a • x) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hD (a : Γ) : MeasurableSet (DΓ a) := by
    have hW_set : MeasurableSet {p : ℕ × ℕ | φ a ∈ W p.1 p.2} :=
      (Set.to_countable _).measurableSet
    exact (hC.inter ((measurable_id.prodMk (hmΓ a)) hB)).inter
      ((hc.prodMk (hc.comp (hmΓ a))) hW_set)
  have hpΓ (a : Γ) : μC.map (fun x : X => a • x) = μC := by
    have he : (fun x : X => (φ a) • x) ⁻¹' D = D := by
      ext x
      exact countableOrbitSet_invariant (φ a) x
    have hm' : Measurable (fun x : X => (φ a) • x) := hmΓ a
    change (μ.restrict D).map (fun x : X => (φ a) • x) = μC
    rw [← he,← Measure.restrict_map hm' hC,hp]
  have hR (x y : X) : printedCountableOrbitAllowed c W B x y ↔
      ∃ a : Γ, x ∈ DΓ a ∧ a • x = y := by
    constructor
    · rintro ⟨hxc,hxy,h⟩
      have horb : (range (fun a : G => a • x)).Countable := hxc
      have hae : Measurable (fun p : G => p • x) :=
        hm.comp (measurable_id.prodMk measurable_const)
      obtain ⟨a,ha,he⟩ := (open_displacement_countable_translators φ hφ x y horb hae _ (hW _ _)).mp h
      refine ⟨a,?_,he⟩
      have hxy' : (x, (φ a) • x) ∈ B := he.symm ▸ hxy
      have ha' : φ a ∈ W (c x) (c ((φ a) • x)) := by rwa [he]
      exact ⟨⟨hxc,hxy'⟩,ha'⟩
    · rintro ⟨a,⟨⟨hxc,hxy⟩,ha⟩,he⟩
      change (φ a) • x = y at he
      exact ⟨hxc,he ▸ hxy,φ a,he ▸ ha,he⟩

  have hCap' : (μC.restrict A).map T ≤ νC := by
    rw [← partialGraphLaw_target μC A hT]
    exact hCap
  have hSeedFloor : (partialGraphLaw μC A T).snd ≤
      μC.withDensity (fun x => (⌊(νC.rnDeriv μC x).toReal⌋₊ : ℝ≥0∞)) := by
    rw [partialGraphLaw_target μC A hT]
    exact countable_pmp_map_push_le_floor μC νC DΓ hmΓ hpΓ A hA T hT
      (fun x hx => (hR _ _).mp (hSafe x hx)) hCap'
  refine ⟨hSeedFloor,?_⟩
  obtain ⟨F,mF,hR',hTarget,hDom,hGain,hCost,hComparison⟩ :=
    countable_pmp_action_deterministic_frontier_with_depth μC νC DΓ hD hmΓ hpΓ A hA T hT
      (fun x hx => (hR _ _).mp (hSafe x hx)) hCap' K
  have hLegal (x y : X) (h : F x = .inl y) : printedCountableOrbitAllowed c W B x y :=
    (hR _ _).mpr (hR' x y h)
  let x₀ := Classical.choice ‹Nonempty X›
  let φ (p : X × (X ⊕ Unit)) := (p.1,sumValueOr x₀ p.2)
  have mφ : Measurable φ := measurable_fst.prodMk ((measurable_sumValueOr x₀).comp measurable_snd)
  let A' := F ⁻¹' (Sum.inl '' (univ : Set X))
  let U := sumValueOr x₀ ∘ F
  let F₀ : X → X ⊕ Unit := fun x => if x ∈ A then .inl (T x) else .inr ()
  have mA' : MeasurableSet A' := mF MeasurableSet.univ.inl_image
  have mU : Measurable U := (measurable_sumValueOr x₀).comp mF
  have eNew : (slotGraph μC F).map φ = partialGraphLaw μC A' U := slotGraph_to_physical μC x₀ F mF
  have eOld : (slotGraph μC F₀).map φ = partialGraphLaw μC A T := slotGraph_physical_old μC x₀ hA hT
  have hCmp : lawVariation (partialGraphLaw μC A' U) (partialGraphLaw μC A T) ≤
      lawVariation (slotGraph μC F) (slotGraph μC F₀) := by
    rw [lawVariation_congr eNew.symm eOld.symm]
    exact slot_graph_projection_contracts_full_variation _ _ φ mφ
  have mass {P : Measure (X × (X ⊕ Unit))} : (P.map φ).real univ = P.real univ := by
    rw [Measure.real,Measure.map_apply mφ MeasurableSet.univ,preimage_univ]
    rfl
  have mNew : (partialGraphLaw μC A' U).real univ = (slotGraph μC F).real univ := by rw [← eNew,mass]
  have mOld : (partialGraphLaw μC A T).real univ = (slotGraph μC F₀).real univ := by rw [← eOld,mass]
  refine ⟨A',U,mA',mU,?_,?_,?_,?_,?_,?_⟩
  · rintro x ⟨y,_,hy⟩
    simpa [U,hy.symm,sumValueOr] using hLegal x y hy.symm
  · rw [partialGraphLaw_target μC A' mU]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.map_apply mU mS,Measure.restrict_apply (mU mS)]
    have hEq : U ⁻¹' S ∩ A' = F ⁻¹' (Sum.inl '' S) := by
      ext x
      constructor
      · rintro ⟨hx,⟨y,_,hy⟩⟩
        exact ⟨y,by simpa [U,hy.symm,sumValueOr] using hx,hy⟩
      · rintro ⟨y,hy,he⟩
        exact ⟨by simpa [U,he.symm,sumValueOr] using hy,⟨y,mem_univ _,he⟩⟩
    rw [hEq]
    exact hTarget S mS
  · filter_upwards [hDom] with x hx ha
    obtain ⟨y,hy⟩ := hx ha
    exact ⟨y,mem_univ _,hy.symm⟩
  · rw [mOld,mNew]
    exact hGain
  · apply hCmp.trans
    rw [mNew,mOld]
    exact hCost

  · intro σ _ hσ hσX hσY
    rw [mNew]
    have hσ' : ∀ᵐ p ∂σ, ∃ a : Γ, p.1 ∈ DΓ a ∧ a • p.1 = p.2 :=
      hσ.mono fun p hp => (hR _ _).mp hp
    refine ⟨(hComparison σ hσ' hσX hσY).1, ?_⟩
    intro hDepth
    apply (hComparison σ hσ' hσX hσY).2
    have he : {p : X × X | ∃ a : Γ, p.1 ∈ DΓ a ∧ a • p.1 = p.2} =
        {p : X × X | printedCountableOrbitAllowed c W B p.1 p.2} :=
      Set.ext fun p => (hR p.1 p.2).symm
    rwa [he]

#print axioms printed_countable_slots_with_depth_physical

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

theorem complete_partial_map_by_standard_sampling {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] (hm : μ univ = ν univ) {A : Set X} (mA : MeasurableSet A)
    {T : X → Y} (mT : Measurable T) (hT : (partialGraphLaw μ A T).snd ≤ ν) :
    ∃ F : X → Y, Measurable F ∧ μ.map F = ν ∧ (∀ x ∈ A, F x = T x) := by
  have cap : (μ.restrict A).map T ≤ ν := by
    rw [← partialGraphLaw_target μ A mT]
    exact hT
  let α := μ.restrict Aᶜ
  let β := ν - (μ.restrict A).map T
  have he : α univ = β univ := completion_residual_equal_mass μ ν hm mA mT cap
  let _ : NullSingletonClass α :=
    ⟨fun x => nonpos_iff_eq_zero.mp (((Measure.restrict_le_self : α ≤ μ) {x}).trans (measure_singleton x).le)⟩
  obtain ⟨U,mU,hU⟩ := sample_equal_finite_totals α β he (fun a b _ _ _ => by
    let _ : Nonempty X := nonempty_of_isProbabilityMeasure a
    obtain ⟨r,mr,hr⟩ := exists_uniform_read a
    obtain ⟨g,mg,hg⟩ := exists_uniform_sample b
    exact ⟨g ∘ r,mg.comp mr,by rw [← Measure.map_map mg mr,hr,hg]⟩)
  exact completion_paste_exact μ ν mA mT mU cap hU

theorem split_reflecting_fractional_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) {D : Set X} {C : Set Y} (mD : MeasurableSet D) (mC : MeasurableSet C)
    (R : Set (X × Y)) (hR : ∀ᵐ z ∂π, z ∈ R) (matchCut : ∀ z ∈ R, z.1 ∈ D ↔ z.2 ∈ C) :
    let Q := π.restrict (Prod.fst ⁻¹' D)
    Q.fst = π.fst.restrict D ∧ Q.snd = π.snd.restrict C ∧
      (∀ᵐ p ∂Q, p.1 ∈ D ∧ p ∈ R) := by
  let Q := π.restrict (Prod.fst ⁻¹' D)
  have e : (Prod.fst ⁻¹' D : Set (X×Y)) =ᵐ[π] Prod.snd ⁻¹' C :=
    hR.mono fun p hp => propext (matchCut p hp)
  have e' : Q = π.restrict (Prod.snd ⁻¹' C) := Measure.restrict_congr_set e
  exact ⟨(Measure.restrict_map measurable_fst mD).symm,
    by change Q.snd = π.snd.restrict C; rw [e']; exact (Measure.restrict_map measurable_snd mC).symm,
    (ae_restrict_mem (mD.preimage measurable_fst)).and (hR.filter_mono ae_restrict_le)⟩

/-- Full-success scores and legal partial masses have the same
supremum; completion of an optimal partial map attains it. -/
def fullMapScoreMasses {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (R : Set (X×Y)) : Set ℝ :=
  {v | ∃ T : X → Y, Measurable T ∧ μ.map T = ν ∧ μ.real {x | (x,T x) ∈ R} = v}

theorem fullMapScore_lub_and_max {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] (hm : μ univ = ν univ) {R : Set (X × Y)} (hR : AnalyticSet R) (v : ℝ) :
    (IsLUB (fullMapScoreMasses μ ν R) v ↔ IsLUB (mapBudgetMasses μ ν R) v) ∧
    (IsGreatest (fullMapScoreMasses μ ν R) v ↔ IsGreatest (mapBudgetMasses μ ν R) v) := by
  apply cofinal_budget_lub_and_max
  · rintro s ⟨T,mT,hT,rfl⟩
    exact full_map_success_is_partial_budget μ ν mT hT hR
  · rintro s ⟨A,T,mA,mT,hR',hT,rfl⟩
    obtain ⟨F,mF,hF,hKeep⟩ := complete_partial_map_by_standard_sampling μ ν hm mA mT hT
    refine ⟨_,⟨F,mF,hF,rfl⟩,?_⟩
    refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
    rw [partialGraphLaw_mass μ A mT]
    exact measure_mono fun x hx => by
      change (x,F x) ∈ R
      rw [hKeep x hx]
      exact hR' x hx

#print axioms complete_partial_map_by_standard_sampling
#print axioms split_reflecting_fractional_measure
#print axioms fullMapScore_lub_and_max

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier

noncomputable def localIntegerTarget {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (D : Set X) : Measure X :=
  let μD := μ.restrict D
  let νD := ν.restrict D
  μD.withDensity (fun x => (⌊(νD.rnDeriv μD x).toReal⌋₊ : ℝ≥0∞))

noncomputable def slotsHybridTarget {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (D : Set X) : Measure X :=
  localIntegerTarget μ ν D + ν.restrict Dᶜ

theorem localIntegerTarget_le_restrict {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : Set X) :
    localIntegerTarget μ ν D ≤ ν.restrict D :=
  rnDeriv_floor_capacity_le (μ.restrict D) (ν.restrict D)

theorem slotsHybridTarget_le_original {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : Set X} (mD : MeasurableSet D) :
    slotsHybridTarget μ ν D ≤ ν := by
  exact (add_le_add (localIntegerTarget_le_restrict μ ν D) le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl mD)

theorem slotsHybridTarget_restrict {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : Set X} (mD : MeasurableSet D) :
    (slotsHybridTarget μ ν D).restrict D = localIntegerTarget μ ν D ∧
      (slotsHybridTarget μ ν D).restrict Dᶜ = ν.restrict Dᶜ := by
  unfold slotsHybridTarget localIntegerTarget
  constructor
  · rw [Measure.restrict_add,restrict_withDensity mD,Measure.restrict_restrict mD,
      Measure.restrict_restrict mD,inter_self,inter_compl_self,Measure.restrict_empty,add_zero]
  · rw [Measure.restrict_add,restrict_withDensity mD.compl,Measure.restrict_restrict mD.compl,
      Measure.restrict_restrict mD.compl,compl_inter_self,inter_self,Measure.restrict_empty,
      withDensity_zero_left,zero_add]

theorem slotsHybridTarget_literal_book {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : Set X} (mD : MeasurableSet D) :
    slotsHybridTarget μ ν D = ν.restrict Dᶜ +
      (μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞))).restrict D := by
  rw [slotsHybridTarget,localIntegerTarget,integer_floor_restrict_both μ ν mD,add_comm]

theorem paste_legal_partial_maps_only {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D : Set X} (mD : MeasurableSet D) {F : Set Y} (mF : MeasurableSet F)
    {A B : Set X} (mA : MeasurableSet A) (mB : MeasurableSet B)
    {T U : X → Y} (mT : Measurable T) (mU : Measurable U) (R : Set (X × Y))
    (hA : ∀ x ∈ A, (x,T x) ∈ R) (hB : ∀ x ∈ B, (x,U x) ∈ R)
    (hT : (partialGraphLaw (μ.restrict D) A T).snd ≤ ν.restrict F)
    (hU : (partialGraphLaw (μ.restrict Dᶜ) B U).snd ≤ ν.restrict Fᶜ) :
    ∃ (C : Set X) (V : X → Y), MeasurableSet C ∧ Measurable V ∧
      (∀ x ∈ C, (x,V x) ∈ R) ∧ (partialGraphLaw μ C V).snd ≤ ν ∧
      partialGraphLaw μ C V = partialGraphLaw (μ.restrict D) A T +
        partialGraphLaw (μ.restrict Dᶜ) B U := by
  have hEmpty (ζ₀ : Measure X) : partialGraphLaw ζ₀ ∅ T = 0 := by simp [partialGraphLaw]
  have hCost (q : Measure (X × Y)) [IsFiniteMeasure q] :
      lawVariation q (0 : Measure (X × Y)) ≤ 1*(q.real univ-(0 : Measure (X × Y)).real univ) := by
    rw [lawVariation_eq_sub]
    simp [Measure.real]
  have hCostT := hCost (partialGraphLaw (μ.restrict D) A T)
  have hCostU := hCost (partialGraphLaw (μ.restrict Dᶜ) B U)
  have hEqT : partialGraphLaw (μ.restrict D) ((∅ : Set X) ∩ D) T = 0 := by
    rw [empty_inter,hEmpty]
  have hEqU : partialGraphLaw (μ.restrict Dᶜ) ((∅ : Set X) ∩ Dᶜ) T = 0 := by
    rw [empty_inter,hEmpty]
  have t1 : lawVariation (partialGraphLaw (μ.restrict D) A T)
        (partialGraphLaw (μ.restrict D) ((∅ : Set X) ∩ D) T) ≤
      1*((partialGraphLaw (μ.restrict D) A T).real univ -
        (partialGraphLaw (μ.restrict D) ((∅ : Set X) ∩ D) T).real univ) := by
    rwa [lawVariation_congr rfl hEqT,hEqT]
  have t2 : lawVariation (partialGraphLaw (μ.restrict Dᶜ) B U)
        (partialGraphLaw (μ.restrict Dᶜ) ((∅ : Set X) ∩ Dᶜ) T) ≤
      1*((partialGraphLaw (μ.restrict Dᶜ) B U).real univ -
        (partialGraphLaw (μ.restrict Dᶜ) ((∅ : Set X) ∩ Dᶜ) T).real univ) := by
    rwa [lawVariation_congr rfl hEqU,hEqU]
  obtain ⟨C,V,mC,mV,_,hV,hCap,hLaw,_⟩ :=
    partialGraph_paste_frontier μ ν MeasurableSet.empty mA mB mD mF mT mT mU R hA hB
      (by simp) (by simp) hT hU 1 t1 t2
  exact ⟨C,V,mC,mV,hV,hCap,hLaw⟩

#print axioms slotsHybridTarget_literal_book
#print axioms slotsHybridTarget_restrict
#print axioms paste_legal_partial_maps_only

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.SharpRepair

/-- A genuine cut parameterized by the action's supported relation.
The projected right observation is the actual endpoint, so both
marginals restrict using the same component, not an independent quota. -/
theorem action_edge_respects_countable_orbits {G X K : Type*} [Group G]
    [TopologicalSpace G] [MulAction G X]
    (color : X → ℕ) (V : ℕ → ℕ → Set G) (E : K → Set (X×X))
    (Family : ℕ → ℕ → Set (Set K)) (p : X×X)
    (h : p ∈ calibratedOrbitEdge color V E Family) :
    p.1 ∈ countableOrbitSet (G := G) ↔ p.2 ∈ countableOrbitSet (G := G) := by
  obtain ⟨a,_,ha⟩ := h.1
  change a • p.1 = p.2 at ha
  rw [← ha]
  exact (countableOrbitSet_invariant a p.1).symm

/-- Both deterministic and actual fractional floored budgets have
exactly the same upper bounds. This does not claim fractional
attainment or deterministic attainment at infinite depth. -/
theorem printed_slots_budget_upperBounds_nonempty_tests {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j)) :
    let D := countableOrbitSet (G := G) (X := X)
    let R := calibratedOrbitEdge color V E Family
    upperBounds (mapBudgetMasses μ ν R) =
      upperBounds (fractionalBudgetMasses μ (slotsHybridTarget μ ν D) R) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  intro D R
  let μD := μ.restrict D
  let μN := μ.restrict Dᶜ
  let νD := ν.restrict D
  let νN := ν.restrict Dᶜ
  let τ := slotsHybridTarget μ ν D
  let τD := localIntegerTarget μ ν D
  let B := observedDisagreementSet color E Family
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have mB : MeasurableSet B := measurable_observedDisagreementSet mc E mE Family
  have hRD (x y : X) : printedCountableOrbitAllowed color V B x y ↔ x ∈ D ∧ (x,y) ∈ R := by
    change (x ∈ D ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y) ∧ _) ↔
      (x ∈ D ∧ _ ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y))
    tauto
  have hEdgeD (x y : X) (h : (x,y) ∈ R) : x ∈ D ↔ y ∈ D :=
    action_edge_respects_countable_orbits color V E Family (x,y) h
  have hEdgeN (x y : X) (h : (x,y) ∈ R) : x ∈ Dᶜ ↔ y ∈ Dᶜ := not_congr (hEdgeD x y h)
  have hDiffuse (x : X) (hx : x ∈ Dᶜ) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
    fun hs => hx (orbit_countable_of_open_stabilizer x hs)
  have hPresN (g : G) : MeasurePreserving (fun x : X => g • x) μN μN :=
    measurePreserving_restrict_invariant (hμ g) mD.compl
      (fun x => not_congr (countableOrbitSet_invariant g x))
  have hτD : τ.restrict D = τD := (slotsHybridTarget_restrict μ ν mD).1
  have hτN : τ.restrict Dᶜ = νN := (slotsHybridTarget_restrict μ ν mD).2
  have hMF : mapBudgetMasses μ ν R ⊆ fractionalBudgetMasses μ τ R := by
    rintro _ ⟨A,T,mA,mT,hOK,hcap,rfl⟩
    let π := partialGraphLaw μ A T
    have hX : π.fst ≤ μ := (partialGraphLaw_source μ A mT).trans_le Measure.restrict_le_self
    have he : MeasurableEmbedding (fun x : X => (x,T x)) :=
      (measurable_id.prodMk mT).measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
    have hπ : ∀ᵐ z ∂π, z ∈ R := (he.ae_map_iff).2 ((ae_restrict_mem mA).mono hOK)
    have hA (x : X) (hx : x ∈ A ∩ D) : printedCountableOrbitAllowed color V B x (T x) :=
      (hRD _ _).2 ⟨hx.2,hOK x hx.1⟩
    have hAD : (partialGraphLaw μD (A ∩ D) T).snd ≤ νD :=
      (partialGraph_restrict_target μ mA mD mD mT (fun x hx => hEdgeD _ _ (hOK x hx))).trans_le
        (Measure.restrict_mono Subset.rfl hcap)
    have hFloor : (partialGraphLaw μD (A ∩ D) T).snd ≤ τD :=
      (printed_countable_slots_with_depth_physical μ ν mAct (fun g => (hμ g).map_eq)
        color mc V oV B mB (A ∩ D) (mA.inter mD) T mT hA hAD 0).1
    have hAN : (partialGraphLaw μN (A ∩ Dᶜ) T).snd ≤ νN :=
      (partialGraph_restrict_target μ mA mD.compl mD.compl mT (fun x hx => hEdgeN _ _ (hOK x hx))).trans_le
        (Measure.restrict_mono Subset.rfl hcap)
    refine ⟨π,inferInstance,hX,?_,hπ,rfl⟩
    change (partialGraphLaw μ A T).snd ≤ τD+νN
    rw [partialGraph_split_source μ mA mD mT,Measure.snd,Measure.map_add _ _ measurable_snd]
    exact add_le_add hFloor hAN
  apply Set.Subset.antisymm
  swap
  · intro v hv w hw
    exact hv (hMF hw)
  intro v hV w hw
  obtain ⟨σ,finσ,hσX,hσY,hσ,hm⟩ := hw
  let _ : IsFiniteMeasure σ := finσ
  let σD := σ.restrict (Prod.fst ⁻¹' D)
  let σN := σ.restrict (Prod.fst ⁻¹' Dᶜ)
  obtain ⟨hDX,hDY,hDrel⟩ := split_reflecting_fractional_measure σ mD mD R hσ
    (fun p h => hEdgeD p.1 p.2 h)
  obtain ⟨hNX,hNY,hNrel⟩ := split_reflecting_fractional_measure σ mD.compl mD.compl R hσ
    (fun p h => hEdgeN p.1 p.2 h)
  have hsplit : σ = σD+σN := by
    simpa only [σD,σN,preimage_compl] using (Measure.restrict_add_restrict_compl
      (μ := σ) (mD.preimage measurable_fst)).symm
  have hMass : w = σD.real univ + σN.real univ := by rw [← hm,hsplit,measureReal_add_apply]
  have hDcapX : σD.fst ≤ μD := hDX.trans_le (Measure.restrict_mono Subset.rfl hσX)
  have hDcapY : σD.snd ≤ τD := hDY.trans_le ((Measure.restrict_mono Subset.rfl hσY).trans_eq hτD)
  have hNcapX : σN.fst ≤ μN := hNX.trans_le (Measure.restrict_mono Subset.rfl hσX)
  have hNcapY : σN.snd ≤ νN := hNY.trans_le ((Measure.restrict_mono Subset.rfl hσY).trans_eq hτN)
  have hDsafe : ∀ᵐ p ∂σD, printedCountableOrbitAllowed color V B p.1 p.2 :=
    hDrel.mono (fun p hp => (hRD _ _).2 hp)
  have hNsafe : ∀ᵐ p ∂σN, p ∈ R := hNrel.mono (fun _ hp => hp.2)
  obtain ⟨_,⟨C,U,mC,mU,hCU,hCcap,rfl⟩,hNtop⟩ :=
    diffuse_budget_mass_cofinality mAct μN νN hPresN mD.compl hDiffuse (ae_restrict_mem mD.compl)
      mc V oV E mE hE Family hUp _ ⟨σN,inferInstance,hNcapX,hNcapY,hNsafe,rfl⟩
  by_contra! hn
  have hz : 0 < w-v := sub_pos.2 hn
  obtain ⟨K,hK⟩ := exists_nat_gt (μ.real univ / (w-v))
  have hFar : μ.real univ < (K : ℝ)*(w-v) := (div_lt_iff₀ hz).mp hK
  have hEmpty : (partialGraphLaw μD ∅ (id : X → X)).snd ≤ νD := by
    simpa [partialGraphLaw,Measure.snd] using (Measure.zero_le νD)
  obtain ⟨_,A,T,mA,mT,hAT,hAcap,_,_,_,hApprox⟩ :=
    printed_countable_slots_with_depth_physical μ ν mAct (fun g => (hμ g).map_eq)
      color mc V oV B mB ∅ MeasurableSet.empty id measurable_id (by simp) hEmpty K
  obtain ⟨P,F,mP,mF,hPF,hPcap,hL⟩ := paste_legal_partial_maps_only μ ν mD mD mA mC mT mU R
    (fun x hx => ((hRD x (T x)).1 (hAT x hx)).2) hCU hAcap hCcap
  have hmTop : (partialGraphLaw μD A T).real univ + (partialGraphLaw μN C U).real univ ≤ v := by
    rw [← measureReal_add_apply, ← hL]
    exact hV ⟨P,F,mP,mF,hPF,hPcap,rfl⟩
  have hBudget : (partialGraphLaw μD A T).real univ ≤ μ.real univ := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [partialGraphLaw_mass μD A mT]
    calc
      μD A ≤ μD univ := measure_mono (subset_univ _)
      _ ≤ μ univ := (Measure.restrict_le_self : μD ≤ μ) _
  have hdiff : w-v ≤ σD.real univ - (partialGraphLaw μD A T).real univ := by
    linarith
  have hFin := (hApprox σD hDsafe hDcapX hDcapY).1
  have hFinal := (mul_le_mul_of_nonneg_right hdiff (show 0 ≤ (K : ℝ)+1 by positivity)).trans
    (hFin.trans hBudget)
  linarith

#print axioms action_edge_respects_countable_orbits
#print axioms printed_slots_budget_upperBounds_nonempty_tests

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.SharpRepair

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

variable {U : Type*} [MeasurableSpace U]

/-- The total positive measure is the increasing limit of its finite
initial sums, with no comparison of supports implicit in the limit. -/
theorem measure_sum_le_of_initial (μ : ℕ → Measure U) (ν : Measure U)
    (h : ∀ n, ∑ i ∈ Finset.range n, μ i ≤ ν) : Measure.sum μ ≤ ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.sum_apply _ hs]
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hn := h n s
  rwa [Measure.finsetSum_apply] at hn

theorem add_measure_sum_le_of_initial (ρ : Measure U) (μ : ℕ → Measure U) (ν : Measure U)
    (h : ∀ n, ρ + ∑ i ∈ Finset.range n, μ i ≤ ν) : ρ + Measure.sum μ ≤ ν := by
  have he : ρ + Measure.sum μ = Measure.sum (fun
    | 0 => ρ
    | n+1 => μ n) := by
    ext s hs
    rw [Measure.add_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [he]
  apply measure_sum_le_of_initial
  intro n
  cases n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Measure.zero_le _
  | succ n =>
    rw [Finset.sum_range_succ']
    simpa only [add_comm] using h n

/-- Exact telescoping of the entire positive correction law. -/
theorem balanced_prefix (π F D : ℕ → Measure U)
    (h : ∀ n, π (n+1) + D n = π n + F n) (n : ℕ) :
    π n + (∑ i ∈ Finset.range n, D i) = π 0 + ∑ i ∈ Finset.range n, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    calc
      _ = (π (n+1) + D n) + (∑ i ∈ Finset.range n, D i) := by ac_rfl
      _ = (π n + (∑ i ∈ Finset.range n, D i)) + F n := by rw [h]; ac_rfl
      _ = _ := by rw [ih,add_assoc]

/-- If no finite sequence overspends a positive account, its entire
countable expenditure also fits that original physical account. -/
theorem balanced_total_le (π F D : ℕ → Measure U)
    (h : ∀ n, π (n+1) + D n = π n + F n) :
    Measure.sum D ≤ π 0 + Measure.sum F := by
  apply measure_sum_le_of_initial
  intro n
  calc
    _ ≤ π n + ∑ i ∈ Finset.range n, D i := by
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.add_apply]
      exact le_add_left le_rfl
    _ = π 0 + ∑ i ∈ Finset.range n, F i := balanced_prefix π F D h n
    _ ≤ π 0 + Measure.sum F := by
      gcongr
      apply Measure.le_iff.mpr
      intro s hs
      rw [Measure.finsetSum_apply,Measure.sum_apply _ hs]
      exact ENNReal.sum_le_tsum (Finset.range n)

#print axioms balanced_total_le

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem measure_sum_fst_commute (F : ℕ → Measure (X × Y)) :
    (Measure.sum F).fst = Measure.sum (fun n => (F n).fst) :=
  Measure.map_sum measurable_fst.aemeasurable

private theorem measure_sum_snd_commute (F : ℕ → Measure (X × Y)) :
    (Measure.sum F).snd = Measure.sum (fun n => (F n).snd) :=
  Measure.map_sum measurable_snd.aemeasurable

theorem physical_ledger_converges (π F D : ℕ → Measure (X × Y))
    [hπFin : IsFiniteMeasure (π 0)] [IsFiniteMeasure (Measure.sum F)]
    (A : ℕ → Measure X) (B : ℕ → Measure Y) (a : Measure X) (b : Measure Y)
    (h : ∀ n, π (n+1) + D n = π n + F n)
    (hA : ∀ n, (F n).fst = A n + (D n).fst)
    (hB : ∀ n, (F n).snd = B n + (D n).snd)
    (hπA : ∀ n, (π n).fst ≤ a) (hπB : ∀ n, (π n).snd ≤ b)
    (S : Set (X × Y)) (hπS : ∀ᵐ z ∂π 0, z ∈ S)
    (hFS : ∀ n, ∀ᵐ z ∂F n, z ∈ S) :
    let ρ := π 0 + Measure.sum F - Measure.sum D
    ∃ fin : IsFiniteMeasure ρ, letI := fin
      ρ.fst = (π 0).fst + Measure.sum A ∧ ρ.snd = (π 0).snd + Measure.sum B ∧
      ρ.fst ≤ a ∧ ρ.snd ≤ b ∧ (∀ᵐ z ∂ρ, z ∈ S) ∧
      ρ univ = π 0 univ + ∑' n, A n univ := by
  intro ρ
  have hh := balanced_total_le π F D h
  let _ : IsFiniteMeasure (Measure.sum D) := isFiniteMeasure_of_le _ hh
  have hDef : ρ + Measure.sum D = π 0 + Measure.sum F :=
    Measure.sub_add_cancel_of_le hh
  have hFin : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ Measure.sub_le
  have hδA (n : ℕ) : (π (n+1)).fst = (π n).fst + A n := by
    have hc := congrArg Measure.fst (h n)
    rw [Measure.fst_add,Measure.fst_add,hA,← add_assoc] at hc
    have hDfin : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _
      (Measure.le_sum D n)
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (D n).fst) hc
  have hδB (n : ℕ) : (π (n+1)).snd = (π n).snd + B n := by
    have hc := congrArg Measure.snd (h n)
    rw [Measure.snd_add,Measure.snd_add,hB,← add_assoc] at hc
    have hDfin : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _
      (Measure.le_sum D n)
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (D n).snd) hc
  have hAc (n : ℕ) : (π n).fst = (π 0).fst + ∑ i ∈ Finset.range n, A i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδA,ih,Finset.sum_range_succ,add_assoc]
  have hBc (n : ℕ) : (π n).snd = (π 0).snd + ∑ i ∈ Finset.range n, B i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδB,ih,Finset.sum_range_succ,add_assoc]
  have hAFin : ρ.fst = (π 0).fst + Measure.sum A := by
    have hc := congrArg Measure.fst hDef
    rw [Measure.fst_add,Measure.fst_add,measure_sum_fst_commute,measure_sum_fst_commute] at hc
    simp_rw [hA,← Measure.sum_add_sum,← add_assoc] at hc
    rw [← measure_sum_fst_commute D] at hc
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (Measure.sum D).fst) hc
  have hBFin : ρ.snd = (π 0).snd + Measure.sum B := by
    have hc := congrArg Measure.snd hDef
    rw [Measure.snd_add,Measure.snd_add,measure_sum_snd_commute,measure_sum_snd_commute] at hc
    simp_rw [hB,← Measure.sum_add_sum,← add_assoc] at hc
    rw [← measure_sum_snd_commute D] at hc
    simpa only [Measure.add_sub_cancel] using congrArg (fun q => q - (Measure.sum D).snd) hc
  refine ⟨hFin,hAFin,hBFin,?_,?_,?_,?_⟩
  · rw [hAFin]
    exact add_measure_sum_le_of_initial _ _ _ (fun n => (hAc n) ▸ hπA n)
  · rw [hBFin]
    exact add_measure_sum_le_of_initial _ _ _ (fun n => (hBc n) ▸ hπB n)
  · exact ae_mono Measure.sub_le (ae_add_measure_iff.mpr ⟨hπS,Measure.ae_sum_iff.mpr hFS⟩)
  · have hc := congrArg (fun μ : Measure X => μ univ) hAFin
    simpa only [Measure.fst_univ,Measure.add_apply,Measure.sum_apply _ MeasurableSet.univ] using hc

#print axioms physical_ledger_converges

private theorem signedSubVar_le_local {Z : Type*} [MeasurableSpace Z]
    (F G : Measure Z) [IsFiniteMeasure F] [IsFiniteMeasure G] :
    (F.toSignedMeasure - G.toSignedMeasure).totalVariation ≤ F + G := by
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem physical_ledger_total_variation {π F D : ℕ → Measure (X × Y)}
    [hπFin : IsFiniteMeasure (π 0)] [IsFiniteMeasure (Measure.sum F)]
    (h : ∀ n, π (n+1) + D n = π n + F n)
    (v : ℝ≥0∞) (hv : (Measure.sum F + Measure.sum D) univ ≤ v) :
    let ρ := π 0 + Measure.sum F - Measure.sum D
    ∀ (_ : IsFiniteMeasure ρ),
      (ρ.toSignedMeasure - (π 0).toSignedMeasure).totalVariation univ ≤ v := by
  intro ρ fin
  let _ := fin
  have hh := balanced_total_le π F D h
  let _ : IsFiniteMeasure (Measure.sum D) := isFiniteMeasure_of_le _ hh
  have he : ρ + Measure.sum D = π 0 + Measure.sum F := Measure.sub_add_cancel_of_le hh
  have hSigned := Measure.toSignedMeasure_congr he
  rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add] at hSigned
  have heq : ρ.toSignedMeasure - (π 0).toSignedMeasure =
      (Measure.sum F).toSignedMeasure - (Measure.sum D).toSignedMeasure := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact hSigned.trans (add_comm _ _)
  rw [heq]
  exact (signedSubVar_le_local _ _ univ).trans hv

theorem physical_path_increment_sum_le (δ : ℕ → ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (h : ∀ n, a (n+1) = a n + δ n) (v : ℝ≥0∞)
    (ha : ∀ n, a n ≤ v) (ha₀ : a 0 ≠ ⊤) :
    (∑' n, δ n) ≤ v - a 0 := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hh (k : ℕ) : a k = a 0 + ∑ i ∈ Finset.range k, δ i := by
    induction k with
    | zero => simp
    | succ k ih => rw [h,ih,Finset.sum_range_succ,add_assoc]
  have hr : a 0 + ∑ i ∈ Finset.range n, δ i ≤ v := (hh n) ▸ ha n
  have hr' := tsub_le_tsub_right hr (a 0)
  rwa [add_comm (a 0),ENNReal.add_sub_cancel_right ha₀] at hr'

#print axioms physical_ledger_total_variation
#print axioms physical_path_increment_sum_le


section CountableOptimization

set_option maxHeartbeats 2000000 in
/-- A single exact optimizer of the physical plan is constructed from
a cofinal list of physical witnesses, using only bounded total gain
and the finite no-shortcut depth. -/
theorem physical_repair_to_cofinal_optimum [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)] {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P₀ : PhysicalFeasiblePlan a b S)
    (T : ℕ → PhysicalFeasiblePlan a b S) (v : ℝ≥0∞)
    (hvt : v ≠ ⊤) (hUpper : ∀ P : PhysicalFeasiblePlan a b S, P.law univ ≤ v)
    (hCof : v ≤ ⨆ n, (T n).law univ) (hD : physicalRepairDepth S ≠ ⊤) :
    ∃ P : PhysicalFeasiblePlan a b S, P.law univ = v ∧
      (P.law.toSignedMeasure - P₀.law.toSignedMeasure).totalVariation univ ≤
        (2*physicalRepairDepth S+1) * (v-P₀.law univ) := by
  let d := physicalRepairDepth S
  let P : ℕ → PhysicalFeasiblePlan a b S :=
    Nat.rec P₀ (fun n p => (physicalRepairStep hS x₀ y₀ p (T n)).out)
  let E (n : ℕ) := physicalRepairStep hS x₀ y₀ (P n) (T n)
  have hOut (n : ℕ) : P (n+1) = (E n).out := rfl
  let π (n : ℕ) := (P n).law
  let F (n : ℕ) := pathForwardLaw (E n).bank
  let D (n : ℕ) := pathBackwardLaw (E n).bank
  let A (n : ℕ) := pathStartLaw (E n).bank
  let B (n : ℕ) := pathEndLaw (E n).bank
  let δ (n : ℕ) := A n univ
  have hFinZero : IsFiniteMeasure (π 0) := physicalSubplanFinite P₀
  have hδ (n : ℕ) : π (n+1) univ = π n univ + δ n :=
    (congrArg (fun j : PhysicalFeasiblePlan a b S => j.law univ) (hOut n)).trans (E n).mass
  have hUp (n : ℕ) : π n univ ≤ v := hUpper (P n)
  have hH : (∑' n, δ n) ≤ v - π 0 univ :=
    physical_path_increment_sum_le δ (fun n => π n univ) hδ v hUp (@measure_ne_top _ _ (π 0) hFinZero univ)
  have hDmass (n : ℕ) : D n univ ≤ d * δ n :=
    pathBank_backward_cap (E n).bank d (E n).cap
  have hFmass (n : ℕ) : F n univ = δ n + D n univ := by
    have h := congrArg (fun m : Measure X => m univ) (pathBank_boundary (E n).bank).1
    simpa only [Measure.fst_univ,Measure.add_apply] using h
  have hSumD : (Measure.sum D) univ ≤ d * (∑' n, δ n) := by
    rw [Measure.sum_apply _ MeasurableSet.univ,← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hDmass
  have hSumF : (Measure.sum F) univ = (∑' n, δ n) + (Measure.sum D) univ := by
    rw [Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hFmass]
    exact ENNReal.tsum_add
  have hVarMass : (Measure.sum F + Measure.sum D) univ ≤ (2*d+1) * (v-π 0 univ) := by
    rw [Measure.add_apply,hSumF]
    calc
      _ ≤ (∑' n, δ n) + d * (∑' n, δ n) + d * (∑' n, δ n) := by gcongr
      _ = (2*d+1) * (∑' n, δ n) := by ring
      _ ≤ _ := by gcongr
  have hvt' : v - π 0 univ < ⊤ := (tsub_le_self).trans_lt (lt_top_iff_ne_top.mpr hvt)
  have hFiniteCost : (2*d+1) * (v-π 0 univ) < ⊤ := by
    have h2 : (2 : ℝ≥0∞) < ⊤ := by simp
    have hOne : (1 : ℝ≥0∞) < ⊤ := by simp
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top h2 (lt_top_iff_ne_top.mpr hD),hOne⟩) hvt'
  let _ : IsFiniteMeasure (Measure.sum F) := ⟨(show (Measure.sum F) univ ≤ _ from
    (Measure.le_add_right (le_refl (Measure.sum F))) univ).trans_lt (hVarMass.trans_lt hFiniteCost)⟩
  have hLedger (n : ℕ) : π (n+1) + D n = π n + F n := by
    have he : π (n+1) = π n - D n + F n :=
      (congrArg PhysicalFeasiblePlan.law (hOut n)).trans (E n).physical
    rw [he]
    calc
      _ = (π n - D n + D n) + F n := by ac_rfl
      _ = _ := by
        let _ : IsFiniteMeasure (D n) := isFiniteMeasure_of_le _ (E n).back
        rw [Measure.sub_add_cancel_of_le (E n).back]
  let ρ := π 0 + Measure.sum F - Measure.sum D
  obtain ⟨hFin,hA,hB,hRA,hRB,hRS,hRM⟩ := physical_ledger_converges (hπFin := hFinZero) π F D A B a b hLedger
    (fun n => (pathBank_boundary (E n).bank).1)
    (fun n => (pathBank_boundary (E n).bank).2)
    (fun n => (P n).first) (fun n => (P n).second) S P₀.carried (fun n => (E n).support)
  let r : PhysicalFeasiblePlan a b S := ⟨ρ,hRA,hRB,hRS⟩
  have hTot (n : ℕ) : π n univ = π 0 univ + ∑ i ∈ Finset.range n, δ i := by
    induction n with
    | zero => simp
    | succ n ih => rw [hδ,ih,Finset.sum_range_succ,add_assoc]
  have hMt (n : ℕ) : π n univ ≤ ρ univ := by
    rw [hTot,hRM]
    have hs := ENNReal.sum_le_tsum (f := δ) (Finset.range n)
    gcongr
  have hT (n : ℕ) : (T n).law univ ≤ π (n+1) univ := by
    rw [hδ,show δ n = (T n).law univ - π n univ from (E n).gain]
    by_cases hh : (T n).law univ ≤ π n univ
    · exact hh.trans (le_add_right le_rfl)
    · rw [add_comm,tsub_add_cancel_of_le (le_of_not_ge hh)]
  have hVlo : v ≤ ρ univ := hCof.trans (iSup_le fun n => (hT n).trans (hMt (n+1)))
  have hVhi : ρ univ ≤ v := hUpper r
  refine ⟨r,le_antisymm hVhi hVlo,?_⟩
  exact physical_ledger_total_variation (hπFin := hFinZero) hLedger _ hVarMass hFin

end CountableOptimization

#print axioms physical_repair_to_cofinal_optimum


theorem exists_cofinal_ennreal_list {T : Type*} (t₀ : T) (value : T → ℝ≥0∞)
    (hV : (⨆ t, value t) ≠ ⊤) :
    ∃ list : ℕ → T, (⨆ n, value (list n)) = ⨆ t, value t := by
  classical
  let v := ⨆ t, value t
  let f (q : ℚ) : T := if h : ∃ t, ENNReal.ofReal (q : ℝ) < value t then Classical.choose h else t₀
  let list (n : ℕ) : T := ((Encodable.decode (α := ℚ) n).map f).getD t₀
  refine ⟨list,le_antisymm (iSup_le (fun n => le_iSup value (list n))) ?_⟩
  by_contra! h
  let w := ⨆ n, value (list n)
  have hw : w ≠ ⊤ := ne_top_of_lt h
  have hs : w.toReal < v.toReal := (ENNReal.toReal_lt_toReal hw hV).mpr h
  obtain ⟨q,hqw,hqv⟩ := exists_rat_btwn hs
  have hqn : 0 ≤ (q : ℝ) := ENNReal.toReal_nonneg.trans hqw.le
  have hqwv : w < ENNReal.ofReal (q : ℝ) := by
    apply (ENNReal.toReal_lt_toReal hw ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hqn] using hqw
  have hqvv : ENNReal.ofReal (q : ℝ) < v := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hV).mp
    simpa only [ENNReal.toReal_ofReal hqn] using hqv
  have ht : ∃ t, ENNReal.ofReal (q : ℝ) < value t := lt_iSup_iff.mp hqvv
  have hf : ENNReal.ofReal (q : ℝ) < value (f q) := by
    simpa only [f,dite_eq_left ht] using Classical.choose_spec ht
  have he : list (Encodable.encode q) = f q := by simp [list,Encodable.encodek]
  apply (not_lt_of_ge (le_iSup (fun n => value (list n)) (Encodable.encode q)))
  rw [he]
  exact hqwv.trans hf

#print axioms exists_cofinal_ennreal_list

section UnqualifiedFiniteOptimum

variable [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [OpensMeasurableSpace (X × Y)]

/-- The finite-depth upper bound in the sharp repair theorem for an
individual analytic relation and actual physical marginals. -/
theorem physical_repair_attains_global_optimum {a : Measure X} {b : Measure Y}
    [IsFiniteMeasure a] [IsFiniteMeasure b] {S : Set (X × Y)} (hS : AnalyticSet S)
    (x₀ : X) (y₀ : Y) (P₀ : PhysicalFeasiblePlan a b S) (hD : physicalRepairDepth S ≠ ⊤) :
    let v := ⨆ P : PhysicalFeasiblePlan a b S, P.law univ
    ∃ P : PhysicalFeasiblePlan a b S, P.law univ = v ∧
      (P.law.toSignedMeasure - P₀.law.toSignedMeasure).totalVariation univ ≤
        (2*physicalRepairDepth S+1) * (v-P₀.law univ) := by
  intro v
  have hV : v ≤ a univ := iSup_le (fun p => by
    have h := p.first univ
    rwa [Measure.fst_univ] at h)
  have hvt := ne_top_of_lt (hV.trans_lt (measure_lt_top a _))
  obtain ⟨T,hT⟩ := exists_cofinal_ennreal_list P₀ (fun P => P.law univ) hvt
  exact physical_repair_to_cofinal_optimum hS x₀ y₀ P₀ T v hvt
    (fun P => le_iSup (fun Q : PhysicalFeasiblePlan a b S => Q.law univ) P) hT.symm.le hD

end UnqualifiedFiniteOptimum

#print axioms physical_repair_attains_global_optimum

end InvariantsUniversality.Transport.SharpRepair


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.SharpRepair

theorem printed_slots_repair_at_finite_depth_nonempty_tests {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν) (k : ℕ)
    (hDepth : physicalRepairDepth (calibratedOrbitEdge color V E Family) ≤ (k : ℝ≥0∞)) :
    let D := countableOrbitSet (G := G) (X := X)
    let R := calibratedOrbitEdge color V E Family
    ∃ (A' : Set X) (U : X → X), MeasurableSet A' ∧ Measurable U ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,U x) ∈ R) ∧ (partialGraphLaw μ A' U).snd ≤ ν ∧
      IsGreatest (mapBudgetMasses μ ν R) ((partialGraphLaw μ A' U).real univ) ∧
      IsGreatest (fractionalBudgetMasses μ (slotsHybridTarget μ ν D) R)
        ((partialGraphLaw μ A' U).real univ) ∧
      lawVariation (partialGraphLaw μ A' U) (partialGraphLaw μ A T) ≤
        (2*(k : ℝ)+1)*((partialGraphLaw μ A' U).real univ - (partialGraphLaw μ A T).real univ) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  intro D R
  let μD := μ.restrict D
  let μN := μ.restrict Dᶜ
  let νD := ν.restrict D
  let νN := ν.restrict Dᶜ
  let τ := slotsHybridTarget μ ν D
  let τD := localIntegerTarget μ ν D
  let B := observedDisagreementSet color E Family
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have mB : MeasurableSet B := measurable_observedDisagreementSet mc E mE Family
  have hRD (x y : X) : printedCountableOrbitAllowed color V B x y ↔ x ∈ D ∧ (x,y) ∈ R := by
    change (x ∈ D ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y) ∧ _) ↔
      (x ∈ D ∧ _ ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y))
    tauto
  have hEdgeD (x y : X) (h : (x,y) ∈ R) : x ∈ D ↔ y ∈ D :=
    action_edge_respects_countable_orbits color V E Family (x,y) h
  have hEdgeN (x y : X) (h : (x,y) ∈ R) : x ∈ Dᶜ ↔ y ∈ Dᶜ := not_congr (hEdgeD x y h)
  have hDiffuse (x : X) (hx : x ∈ Dᶜ) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
    fun hs => hx (orbit_countable_of_open_stabilizer x hs)
  have hPresN (g : G) : MeasurePreserving (fun x : X => g • x) μN μN :=
    measurePreserving_restrict_invariant (hμ g) mD.compl
      (fun x => not_congr (countableOrbitSet_invariant g x))
  have hτD : τ.restrict D = τD := (slotsHybridTarget_restrict μ ν mD).1
  have hτN : τ.restrict Dᶜ = νN := (slotsHybridTarget_restrict μ ν mD).2
  have hCapD : (partialGraphLaw μD (A ∩ D) T).snd ≤ νD :=
    (partialGraph_restrict_target μ mA mD mD mT (fun x hx => hEdgeD _ _ (oldOK x hx))).trans_le
      (Measure.restrict_mono Subset.rfl hT)
  have hCapN : (partialGraphLaw μN (A ∩ Dᶜ) T).snd ≤ νN :=
    (partialGraph_restrict_target μ mA mD.compl mD.compl mT (fun x hx => hEdgeN _ _ (oldOK x hx))).trans_le
      (Measure.restrict_mono Subset.rfl hT)
  have hOldD (x : X) (hx : x ∈ A ∩ D) : printedCountableOrbitAllowed color V B x (T x) :=
    (hRD x (T x)).2 ⟨hx.2,oldOK x hx.1⟩
  let := upgradeStandardBorel X
  let x₀ := Classical.choice ‹Nonempty X›
  have hR : AnalyticSet R := calibratedOrbitEdge_analytic mc oV mE Family mAct
  let _fin : IsFiniteMeasure τ := isFiniteMeasure_of_le ν (slotsHybridTarget_le_original μ ν mD)
  let P0 : PhysicalFeasiblePlan μ τ R :=
    ⟨0,by rw [Measure.fst_zero]; exact Measure.zero_le _,by rw [Measure.snd_zero]; exact Measure.zero_le _,by simp⟩
  have hfDep : physicalRepairDepth R ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) hDepth
  obtain ⟨P,hP,_⟩ := physical_repair_attains_global_optimum hR x₀ x₀ P0 hfDep
  let σ := P.law
  have hPX : σ.fst ≤ μ := P.first
  have hPY : σ.snd ≤ τ := P.second
  have hPS : ∀ᵐ z ∂σ, z ∈ R := P.carried
  have hBig : σ.real univ ∈ upperBounds (fractionalBudgetMasses μ τ R) := by
    rintro w ⟨ρ,hfin,hx,hy,hr,rfl⟩
    let U : PhysicalFeasiblePlan μ τ R := ⟨ρ,hx,hy,hr⟩
    apply ENNReal.toReal_mono (measure_ne_top σ _)
    change U.law univ ≤ P.law univ
    rw [hP]
    exact le_iSup (fun Q : PhysicalFeasiblePlan μ τ R => Q.law univ) U
  let σD := σ.restrict (Prod.fst ⁻¹' D)
  let σN := σ.restrict (Prod.fst ⁻¹' Dᶜ)
  obtain ⟨hDX,hDY,hDrel⟩ := split_reflecting_fractional_measure σ mD mD R hPS
    (fun p h => hEdgeD p.1 p.2 h)
  obtain ⟨hNX,hNY,hNrel⟩ := split_reflecting_fractional_measure σ mD.compl mD.compl R hPS
    (fun p h => hEdgeN p.1 p.2 h)
  have hsplit : σ = σD+σN := by
    simpa only [σD,σN,preimage_compl] using (Measure.restrict_add_restrict_compl
      (μ := σ) (mD.preimage measurable_fst)).symm
  have hDcapX : σD.fst ≤ μD := hDX.trans_le (Measure.restrict_mono Subset.rfl hPX)
  have hDcapY : σD.snd ≤ τD := hDY.trans_le ((Measure.restrict_mono Subset.rfl hPY).trans_eq hτD)
  have hNcapX : σN.fst ≤ μN := hNX.trans_le (Measure.restrict_mono Subset.rfl hPX)
  have hNcapY : σN.snd ≤ νN := hNY.trans_le ((Measure.restrict_mono Subset.rfl hPY).trans_eq hτN)
  have hDsafe : ∀ᵐ p ∂σD, printedCountableOrbitAllowed color V B p.1 p.2 :=
    hDrel.mono (fun p hp => (hRD _ _).2 hp)
  have hNsafe : ∀ᵐ p ∂σN, p ∈ R := hNrel.mono fun _ hp => hp.2
  obtain ⟨_,A_D,T_D,mAD,mTD,hAT,hAcap,hAkeep,_,hDcost,hComparison⟩ :=
    printed_countable_slots_with_depth_physical μ ν mAct (fun g => (hμ g).map_eq)
      color mc V oV B mB (A ∩ D) (mA.inter mD) T mT hOldD hCapD k
  have hLocalDepth : physicalRepairDepth
      {p : X × X | printedCountableOrbitAllowed color V B p.1 p.2} ≤ (k : ℝ≥0∞) := by
    have he : {p : X × X | printedCountableOrbitAllowed color V B p.1 p.2} =
        {p : X × X | p.1 ∈ D ∧ p.2 ∈ univ ∧ (id p.1,id p.2) ∈ R} := by
      ext p
      exact (hRD p.1 p.2).trans (by simp)
    rw [he]
    exact (physicalRepairDepth_active_pullback R id id D univ).trans hDepth
  have hDCmp : σD.real univ ≤ (partialGraphLaw μD A_D T_D).real univ :=
    (hComparison σD hDsafe hDcapX hDcapY).2 hLocalDepth
  let A0 := A ∩ Dᶜ
  let πN := partialGraphLaw μN A0 T
  have hNewN :
      ∃ (C : Set X) (g : X → X), MeasurableSet C ∧ Measurable g ∧ A0 ⊆ C ∧
        (∀ x ∈ C, (x,g x) ∈ R) ∧ (partialGraphLaw μN C g).snd ≤ νN ∧
        σN.real univ ≤ (partialGraphLaw μN C g).real univ ∧
        lawVariation (partialGraphLaw μN C g) πN ≤
          (2*(k : ℝ)+1)*((partialGraphLaw μN C g).real univ-πN.real univ) := by
    by_cases h : πN univ ≤ σN univ
    · obtain ⟨C,g,mC,mg,hkeep,hLegal,hcap,_,hMass,hCost⟩ :=
        calibrated_diffuse_invariant_exact_at_depth mAct μN νN hPresN mD.compl hDiffuse
          (ae_restrict_mem mD.compl) (mA.inter mD.compl) mT mc V oV E mE hE Family hUp
          (fun x hx => oldOK x hx.1) hCapN σN hNcapX hNcapY hNsafe k hDepth h
      exact ⟨C,g,mC,mg,hkeep,hLegal,hcap,hMass.ge,hCost⟩
    · refine ⟨A0,T,mA.inter mD.compl,mT,Subset.rfl,fun x hx => oldOK x hx.1,hCapN,?_,?_⟩
      · exact ENNReal.toReal_mono (measure_ne_top _ _) (le_of_not_ge h)
      · simp [πN,lawVariation,SignedMeasure.totalVariation_zero,Measure.real]
  obtain ⟨A_N,T_N,mAN,mTN,hNkeep,hNT,hNcap,hNCmp,hNcost⟩ := hNewN
  obtain ⟨C,g,mC,mg,hKeep,hOK,hν,hGraph,hCost⟩ := partialGraph_paste_frontier μ ν
    mA mAD mAN mD mD mT mTD mTN R (fun x hx => ((hRD _ _).1 (hAT x hx)).2) hNT
    hAkeep (Eventually.of_forall fun _ hx => hNkeep hx) hAcap hNcap (2*(k : ℝ)+1) hDcost hNcost
  have hComp : σ.real univ ≤ (partialGraphLaw μ C g).real univ := by
    rw [hsplit,hGraph,measureReal_add_apply,measureReal_add_apply]
    exact add_le_add hDCmp hNCmp
  have hEqUpper := printed_slots_budget_upperBounds_nonempty_tests mAct μ ν hμ mc V oV E mE hE Family hUp
  have hBigMap : σ.real univ ∈ upperBounds (mapBudgetMasses μ ν R) := by
    rw [hEqUpper]; exact hBig
  have hM : (partialGraphLaw μ C g).real univ ∈ mapBudgetMasses μ ν R :=
    ⟨C,g,mC,mg,hOK,hν,rfl⟩
  have hEqMass : (partialGraphLaw μ C g).real univ = σ.real univ := le_antisymm (hBigMap hM) hComp
  obtain ⟨F,mF,hF,hSame⟩ := restore_partial_domain_exact μ mA mC mT mg R oldOK hOK hKeep
  refine ⟨A∪C,F,mA.union mC,mF,subset_union_left,hF,?_ ,?_,?_,?_⟩
  · rwa [hSame]
  · rw [hSame]
    exact ⟨hM,hEqMass.symm ▸ hBigMap⟩
  · rw [hSame,hEqMass]
    exact ⟨⟨σ,inferInstance,hPX,hPY,hPS,rfl⟩,hBig⟩
  · rwa [lawVariation_congr hSame rfl,hSame]

#print axioms printed_slots_repair_at_finite_depth_nonempty_tests

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

/-- A finite path depth is exactly an integer, including depth zero
for the empty relation, not simply bounded above by an integer. -/
theorem physicalRepairDepth_eq_nat {X Y : Type*} (R : Set (X × Y))
    (hf : physicalRepairDepth R ≠ ∞) :
    ∃ k : ℕ, physicalRepairDepth R = (k : ℝ≥0∞) := by
  classical
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hf
  let S (k : ℕ) : Prop := k = 0 ∨ ∃ p : List (X×Y), p.length-1 = k ∧
    IsAlternating (fun x y => (x,y) ∈ R) p ∧ IsShortcutFree (fun x y => (x,y) ∈ R) p
  let A := (Finset.range (N+1)).filter S
  have h0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),Or.inl rfl⟩
  let k := A.max' ⟨0,h0⟩
  have hk : k ∈ A := Finset.max'_mem _ _
  refine ⟨k,le_antisymm ?_ ?_⟩
  · apply (physicalRepairDepth_le_iff _ _).2
    intro p hp hs
    have hl := (physicalRepairDepth_le_iff _ _).1 hN.le p hp hs
    have hn : p.length-1 ≤ N := by exact_mod_cast hl
    have hm : p.length-1 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),Or.inr ⟨p,rfl,hp,hs⟩⟩
    exact_mod_cast (Finset.le_max' A _ hm)
  · rcases (Finset.mem_filter.mp hk).2 with h|⟨p,h,ha,hf⟩
    · rw [h,Nat.cast_zero]; exact bot_le
    · rw [← h]
      exact (physicalRepairDepth_le_iff _ _).1 le_rfl p ha hf

#print axioms physicalRepairDepth_eq_nat

end InvariantsUniversality.Transport.SharpRepair

open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.SharpRepair

theorem fractional_budget_has_real_lub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) (R : Set (X × Y)) :
    IsLUB (fractionalBudgetMasses μ ν R) (sSup (fractionalBudgetMasses μ ν R)) := by
  apply isLUB_csSup
  · refine ⟨0,0,inferInstance,?_,?_,by simp,by simp [Measure.real]⟩
    · rw [Measure.fst_zero]; exact Measure.zero_le _
    · rw [Measure.snd_zero]; exact Measure.zero_le _
  · refine ⟨μ.real univ,?_⟩
    rintro _ ⟨π,_,hπX,_,_,rfl⟩
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    rw [← Measure.fst_univ (ρ := π)]
    exact hπX _

/-- Printed value, finite-depth optimal physical extension with full
map completion, and diffuse attained equivalence on the actual
orbit complement. Sharpness is verified by the separate explicit
circle witness. This helper permits an inhabited finite test list;
the public endpoint below also permits the empty list. -/
theorem printed_integer_slots_and_repair_nonempty_tests {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j)) :
    let D := countableOrbitSet (G := G) (X := X)
    let R := calibratedOrbitEdge color V E Family
    let νHat := slotsHybridTarget μ ν D
    let v := sSup (fractionalBudgetMasses μ νHat R)
    IsLUB (fullMapScoreMasses μ ν R) v ∧
    (physicalRepairDepth R ≠ ∞ →
      ∀ (A : Set X) (T : X → X), MeasurableSet A → Measurable T →
        (∀ x ∈ A, (x,T x) ∈ R) → (partialGraphLaw μ A T).snd ≤ ν →
        ∃ (A' : Set X) (U F : X → X), MeasurableSet A' ∧ Measurable U ∧ Measurable F ∧ A ⊆ A' ∧
          (∀ x ∈ A', (x,U x) ∈ R) ∧ (partialGraphLaw μ A' U).snd ≤ ν ∧
          (partialGraphLaw μ A' U).real univ = v ∧
          lawVariation (partialGraphLaw μ A' U) (partialGraphLaw μ A T) ≤
            (2*(physicalRepairDepth R).toReal+1)*(v-(partialGraphLaw μ A T).real univ) ∧
          μ.map F = ν ∧ (∀ x ∈ A', F x = U x) ∧ μ.real {x | (x,F x) ∈ R} = v) ∧
    (∀ w : ℝ, IsGreatest (mapBudgetMasses (μ.restrict Dᶜ) (ν.restrict Dᶜ) R) w ↔
      IsGreatest (fractionalBudgetMasses (μ.restrict Dᶜ) (ν.restrict Dᶜ) R) w) := by
  intro D R νHat v
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let := upgradeStandardBorel X
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have hR : AnalyticSet R := calibratedOrbitEdge_analytic mc oV mE Family mAct
  have hVec := printed_slots_budget_upperBounds_nonempty_tests mAct μ ν hμ mc V oV E mE hE Family hUp
  have hFra : IsLUB (fractionalBudgetMasses μ νHat R) v := fractional_budget_has_real_lub μ νHat R
  have hMaps : IsLUB (mapBudgetMasses μ ν R) v := by
    change IsLeast (upperBounds (mapBudgetMasses μ ν R)) v
    rw [hVec]
    exact hFra
  have hEqMass : μ univ = ν univ := by rw [measure_univ,measure_univ]
  have hFull := ((fullMapScore_lub_and_max μ ν hEqMass hR v).1).2 hMaps
  refine ⟨hFull,?_,?_⟩
  · intro hDepth A T mA mT hOld hν
    obtain ⟨k,hk⟩ := physicalRepairDepth_eq_nat R hDepth
    obtain ⟨A',U,mA',mU,hKeep,hU,hcap,hMap,hMax,hVar⟩ :=
      printed_slots_repair_at_finite_depth_nonempty_tests mAct μ ν hμ mc V oV E mE hE Family hUp
        mA mT hOld hν k hk.le
    have hReal : (partialGraphLaw μ A' U).real univ = v :=
      le_antisymm (hFra.1 hMax.1) (hFra.2 hMax.2)
    obtain ⟨F,mF,hF,hFU⟩ := complete_partial_map_by_standard_sampling μ ν hEqMass mA' mU hcap
    have hSuc := full_map_success_is_partial_budget μ ν mF hF hR
    have hFS : μ.real {x | (x,F x) ∈ R} = v := by
      apply le_antisymm (hMaps.1 hSuc)
      rw [← hReal]
      apply ENNReal.toReal_mono (measure_ne_top μ _)
      rw [partialGraphLaw_mass μ A' mU]
      exact measure_mono (fun x hx => by change (x,F x) ∈ R; rw [hFU x hx]; exact hU x hx)
    refine ⟨A',U,F,mA',mU,mF,hKeep,hU,hcap,hReal,?_,hF,hFU,hFS⟩
    rwa [← hReal,hk,ENNReal.toReal_natCast]
  · intro w
    have hDiffuse (x : X) (hx : x ∈ Dᶜ) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
      fun hs => hx (orbit_countable_of_open_stabilizer x hs)
    have hPres (g : G) : MeasurePreserving (fun x : X => g • x) (μ.restrict Dᶜ) (μ.restrict Dᶜ) :=
      measurePreserving_restrict_invariant (hμ g) mD.compl
        (fun x => not_congr (countableOrbitSet_invariant g x))
    exact (cofinal_budget_lub_and_max (mapBudgetMasses_subset_fractional _ _ R)
      (diffuse_budget_mass_cofinality mAct (μ.restrict Dᶜ) (ν.restrict Dᶜ)
        hPres mD.compl hDiffuse (ae_restrict_mem mD.compl) mc V oV E mE hE Family hUp) w).2

#print axioms printed_integer_slots_and_repair_nonempty_tests

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier InvariantsUniversality.Transport.SharpRepair

theorem printed_integer_slots_and_repair {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j)) :
    let D := countableOrbitSet (G := G) (X := X)
    let R := calibratedOrbitEdge color V E Family
    let νHat := slotsHybridTarget μ ν D
    let v := sSup (fractionalBudgetMasses μ νHat R)
    IsLUB (fullMapScoreMasses μ ν R) v ∧
    (physicalRepairDepth R ≠ ∞ →
      ∀ (A : Set X) (T : X → X), MeasurableSet A → Measurable T →
        (∀ x ∈ A, (x,T x) ∈ R) → (partialGraphLaw μ A T).snd ≤ ν →
        ∃ (A' : Set X) (U F : X → X), MeasurableSet A' ∧ Measurable U ∧ Measurable F ∧ A ⊆ A' ∧
          (∀ x ∈ A', (x,U x) ∈ R) ∧ (partialGraphLaw μ A' U).snd ≤ ν ∧
          (partialGraphLaw μ A' U).real univ = v ∧
          lawVariation (partialGraphLaw μ A' U) (partialGraphLaw μ A T) ≤
            (2*(physicalRepairDepth R).toReal+1)*(v-(partialGraphLaw μ A T).real univ) ∧
          μ.map F = ν ∧ (∀ x ∈ A', F x = U x) ∧ μ.real {x | (x,F x) ∈ R} = v) ∧
    (∀ w : ℝ, IsGreatest (mapBudgetMasses (μ.restrict Dᶜ) (ν.restrict Dᶜ) R) w ↔
      IsGreatest (fractionalBudgetMasses (μ.restrict Dᶜ) (ν.restrict Dᶜ) R) w) := by
  let E' : (K ⊕ Unit) → Set (X × X) := Sum.elim E (fun _ => univ)
  let Fam' (i j : ℕ) : Set (Set (K ⊕ Unit)) := {I | Sum.inl ⁻¹' I ∈ Family i j}
  have mE' : ∀ e, MeasurableSet (E' e) := by
    intro e
    cases e with
    | inl t => exact mE t
    | inr _ => exact MeasurableSet.univ
  have hE' : ∀ e, Equivalence (fun x y => (x,y) ∈ E' e) := by
    intro e
    cases e with
    | inl t => exact hE t
    | inr _ => exact ⟨fun _ => mem_univ _,fun _ => mem_univ _,fun _ _ => mem_univ _⟩
  have hUp' (i j : ℕ) : IsUpperSet (Fam' i j) := fun a b hab h =>
    hUp i j (preimage_mono hab) h
  have hEq : calibratedOrbitEdge color V E' Fam' = calibratedOrbitEdge color V E Family := by
    ext p
    change (_ ∧ Sum.inl ⁻¹' {e | p ∉ E' e} ∈ Family (color p.1) (color p.2)) ↔
      (_ ∧ {e | p ∉ E e} ∈ Family (color p.1) (color p.2))
    rfl
  simpa only [hEq] using printed_integer_slots_and_repair_nonempty_tests mAct μ ν hμ mc V oV
    E' mE' hE' Fam' hUp'

#print axioms printed_integer_slots_and_repair

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.SharpRepair

local instance : MeasurableSpace FrontierCircle := borel _
local instance : BorelSpace FrontierCircle := ⟨rfl⟩

/-- For each exact finite depth, both the finite-orbit and the diffuse
orbit examples have equal atomless probability priors. The legal
identity attains mass one while no physical subplan, let alone a
deterministic repair, at smaller variation factor reaches it. -/
theorem printed_integer_slots_sharp_exact_depth (n : ℕ) (diffuse : Bool) (L : ℝ)
    (hL : L < 2*(n : ℝ)+1) :
    let X := Fin (n+1) × FrontierCircle
    let a := equalRankPrior n frontierCircleLaw
    let S := frontierCircleLegal n diffuse
    let A := frontierOldDomain (U := FrontierCircle) n
    let T := frontierOldMap (U := FrontierCircle) n
    let P := frontierOldGraphLaw n frontierCircleLaw
    letI : IsFiniteMeasure P := frontierOldGraphLaw_finite n frontierCircleLaw
    IsProbabilityMeasure a ∧ NullSingletonClass a ∧ physicalRepairDepth S = (n : ℝ≥0∞) ∧
    MeasurableSet A ∧ Measurable T ∧ P.fst ≤ a ∧ P.snd ≤ a ∧
    P = (a.restrict A).map (fun x => (x,T x)) ∧ (∀ x ∈ A, (x,T x) ∈ S) ∧
    P.real univ = (n : ℝ)/((n : ℝ)+1) ∧
    a.map (id : X → X) = a ∧ a.real {x : X | (x,x) ∈ S} = 1 ∧
    ∀ (Q : Measure (X × X)) [IsFiniteMeasure Q],
      Q.fst ≤ a → Q.snd ≤ a → (∀ᵐ z ∂Q, z ∈ S) →
      (Q.toSignedMeasure-P.toSignedMeasure).totalVariation.real univ ≤ L*(Q.real univ-P.real univ) →
      Q.real univ ≤ (n : ℝ)/((n : ℝ)+1) := by
  intro X a S A T P
  let _ : IsProbabilityMeasure a := equalRankPrior_probability n frontierCircleLaw
  obtain ⟨hPX,hPY⟩ := frontierOldGraphLaw_marginals n frontierCircleLaw
  have hLegal (x : X) (hx : x ∈ A) : (x,T x) ∈ S := by
    change (x,T x) ∈ frontierCircleLegal n diffuse
    rw [frontierCircleLegal_eq]
    have ht (j : Fin (n+1)) : j ≠ 0 → backwardLabel n j ≤ j :=
      Fin.cases (fun hh => False.elim (hh rfl))
        (fun i _ => by simpa only [backwardLabel_succ] using
          (show i.castSucc ≤ i.succ from Fin.castSucc_lt_succ.le)) j
    exact ⟨ht x.1 hx,Or.inr rfl⟩
  have hFull : {x : X | (x,x) ∈ S} = univ :=
    eq_univ_of_forall (InvariantsUniversality.Transport.Transfer.frontierCircleLegal_identity n diffuse)
  refine ⟨inferInstance,frontierCirclePrior_diffuse n,frontierCircle_exact_depth n diffuse,
    measurable_frontierOldDomain n,measurable_frontierOldMap n,hPX,hPY,rfl,hLegal,
    frontierOldGraphLaw_mass n frontierCircleLaw,Measure.map_id,by rw [hFull]; simp [Measure.real],?_⟩
  intro Q _ hQX hQY hQS hCost
  have hQR : ∀ᵐ z ∂Q, z ∈ equalRankRelation n (fun x y => diffuse = true ∨ x = y) := by
    simpa only [S,frontierCircleLegal_eq] using hQS
  exact equal_prior_sharp_no_gain n frontierCircleLaw _ L (fun _ => Or.inr rfl)
    hL Q hQX hQY hQR hCost

#print axioms printed_integer_slots_sharp_exact_depth

end InvariantsUniversality.Transport.SharpRepair
