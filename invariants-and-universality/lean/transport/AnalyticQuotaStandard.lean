module

public import AnalyticHull
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Invariant Borel refinements of finite coanalytic covers. -/

public section

open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
open InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.Transport.AnalyticQuota

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The first exact separation step in the quotient-constraint construction,
including marked invariant Borel subregions. -/
theorem invariant_borel_finite_cover_index
    (E : Setoid X) (hE : AnalyticSet (graphOf E)) (n : ℕ) (P : ℕ → Set X)
    (hP : ∀ i, AnalyticSet (P i)ᶜ)
    (hPI : ∀ i x y, E x y → (x ∈ P i ↔ y ∈ P i))
    (B : Set X) (hB : MeasurableSet B)
    (hBI : ∀ x y, E x y → (x ∈ B ↔ y ∈ B))
    (hcover : ∀ x ∈ B, ∃ i < n, x ∈ P i) :
    ∃ f : X → ℕ, Measurable f ∧ (∀ x y, E x y → f x = f y) ∧
      ∀ x ∈ B, f x < n ∧ x ∈ P (f x) := by
  classical
  induction n generalizing B with
  | zero =>
    refine ⟨fun _ => 0, measurable_const, fun _ _ _ => rfl, ?_⟩
    intro x hx
    obtain ⟨i,hi,_⟩ := hcover x hx
    exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    let A := B ∩ ⋂ i : ℕ, if i < n then (P i)ᶜ else univ
    let D := B ∩ (P n)ᶜ
    have hu := analytic_univ_of_analytic_equivalence hE
    have hBa := analytic_of_measurable_on_analytic_space hu hB
    have hAa : AnalyticSet A := analytic_inter hBa (AnalyticSet.iInter (fun i => by
      by_cases h : i < n
      · simpa [h] using hP i
      · simpa [h] using hu))
    have hDa : AnalyticSet D := analytic_inter hBa (hP n)
    have hAD : ∀ x ∈ A, ∀ y ∈ D, ¬ E x y := by
      intro x hx y hy he
      obtain ⟨i,hi,hip⟩ := hcover x hx.1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | heq
      · have hxi : x ∈ (P i)ᶜ := by simpa [h] using mem_iInter.mp hx.2 i
        exact hxi hip
      · exact hy.2 ((hPI n x y he).mp (heq ▸ hip))
    obtain ⟨C,hAC,hCD,hC,hCs⟩ := exists_invariant_borel_separator hE hAa hDa hAD
    have hCI (x y : X) (he : E x y) : x ∈ C ↔ y ∈ C :=
      ⟨fun hx => hCs x hx y he, fun hy => hCs y hy x (E.symm he)⟩
    have hcover' (x : X) (hx : x ∈ B \ C) : ∃ i < n, x ∈ P i := by
      by_contra! h
      apply hx.2
      refine hAC ⟨hx.1, mem_iInter.mpr fun i => ?_⟩
      by_cases hi : i < n
      · simpa [hi] using h i hi
      · simp [hi]
    obtain ⟨q,hq,hqI,hqA⟩ := ih (B \ C) (hB.diff hC)
      (fun x y he => and_congr (hBI x y he) (not_congr (hCI x y he))) hcover'
    refine ⟨C.piecewise (fun _ => n) q, measurable_const.piecewise hC hq, ?_, ?_⟩
    · intro x y he
      by_cases hx : x ∈ C
      · simp [Set.piecewise, hx, (hCI x y he).mp hx]
      · simp [Set.piecewise, hx, (hCI x y he).not.mp hx, hqI x y he]
    · intro x hx
      by_cases hCx : x ∈ C
      · rw [Set.piecewise_eq_of_mem C _ _ hCx]
        refine ⟨Nat.lt_succ_self n, ?_⟩
        by_contra h
        exact Set.disjoint_left.mp hCD hCx ⟨hx,h⟩
      · rw [Set.piecewise_eq_of_notMem C _ _ hCx]
        exact ⟨(hqA x ⟨hx,hCx⟩).1.trans (Nat.lt_succ_self n), (hqA x ⟨hx,hCx⟩).2⟩


variable {D : Type*} [MetricSpace D] [CompactSpace D] [Nonempty D]
    [MeasurableSpace D] [BorelSpace D]

/-- A Borel integer code for a closed search region that still meets
each invariant compact constraint fibre. -/
private structure SearchCell (E : Setoid X) (F : X → Set D) where
  sets : ℕ → Set D
  center : ℕ → D
  index : X → ℕ
  closed : ∀ j, IsClosed (sets j)
  meas : Measurable index
  invariant : ∀ x y, E x y → index x = index y
  hits : ∀ x, (F x ∩ sets (index x)).Nonempty

omit [MeasurableSpace D] [BorelSpace D] in
private theorem refine_searchCell {E : Setoid X} (hE : AnalyticSet (graphOf E))
    {F : X → Set D}
    (hFI : ∀ x y, E x y → F x = F y)
    (hmiss : ∀ C : Set D, IsClosed C → AnalyticSet {x | ¬ (F x ∩ C).Nonempty})
    (C : SearchCell E F) (r : ℝ) (hr : 0 < r) :
    ∃ C' : SearchCell E F, ∀ x, C'.sets (C'.index x) ⊆ C.sets (C.index x) ∧
      C'.sets (C'.index x) ⊆ Metric.closedBall (C'.center (C'.index x)) r := by
  classical
  obtain ⟨S,_,hS,hcov⟩ := isCompact_univ.finite_cover_balls (X := D) hr
  let : Fintype S := hS.fintype
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let p (j : ℕ) : D := if hj : j < n then (e.symm ⟨j,hj⟩).1 else Classical.choice ‹Nonempty D›
  let B (j : ℕ) := Metric.closedBall (p j) r
  have hBcl (j : ℕ) : IsClosed (B j) := Metric.isClosed_closedBall
  let A (j : ℕ) : Set X := {x | (F x ∩ (C.sets (C.index x) ∩ B j)).Nonempty}
  have hA (j : ℕ) : AnalyticSet (A j)ᶜ := by
    have hu := analytic_univ_of_analytic_equivalence hE
    have he : (A j)ᶜ = ⋃ k : ℕ, {x | C.index x = k} ∩ {x | ¬ (F x ∩ (C.sets k ∩ B j)).Nonempty} := by
      ext x
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, A]
      exact ⟨fun h => ⟨C.index x,rfl,h⟩, by rintro ⟨k,rfl,h⟩; exact h⟩
    rw [he]
    apply AnalyticSet.iUnion
    intro k
    exact analytic_inter
      (analytic_of_measurable_on_analytic_space hu (C.meas (measurableSet_singleton k)))
      (hmiss _ ((C.closed k).inter (hBcl j)))
  have hAI (j : ℕ) (x y : X) (he : E x y) : x ∈ A j ↔ y ∈ A j := by
    change (F x ∩ (C.sets (C.index x) ∩ B j)).Nonempty ↔
      (F y ∩ (C.sets (C.index y) ∩ B j)).Nonempty
    rw [hFI x y he, C.invariant x y he]
  have hcA (x : X) (_ : x ∈ (univ : Set X)) : ∃ j < n, x ∈ A j := by
    obtain ⟨z,hz,hz'⟩ := C.hits x
    obtain ⟨a,ha,hza⟩ := mem_iUnion₂.mp (hcov (mem_univ z))
    let j := e ⟨a,ha⟩
    refine ⟨j.val,j.isLt,z,hz,hz',?_⟩
    have hpa : p j.val = a := by simp [p, j, (e ⟨a,ha⟩).isLt]
    change z ∈ Metric.closedBall (p j.val) r
    rw [hpa]
    exact Metric.ball_subset_closedBall hza
  obtain ⟨j,hj,hjI,hjA⟩ := invariant_borel_finite_cover_index E hE n A hA hAI
    univ MeasurableSet.univ (fun _ _ _ => Iff.rfl) hcA
  let read (x : X) := Nat.pair (C.index x) (j x)
  let sets (k : ℕ) := C.sets k.unpair.1 ∩ B k.unpair.2
  let center (k : ℕ) := p k.unpair.2
  have hread : Measurable read :=
    (measurable_of_countable (Function.uncurry Nat.pair)).comp (C.meas.prodMk hj)
  have hs (x : X) : sets (read x) = C.sets (C.index x) ∩ B (j x) := by
    simp [sets,read,Nat.unpair_pair]
  have hp (x : X) : center (read x) = p (j x) := by
    simp [center,read,Nat.unpair_pair]
  refine ⟨⟨sets,center,read,fun k => (C.closed _).inter (hBcl _),
    hread,fun x y h => by simp only [read,C.invariant x y h,hjI x y h],?_⟩,?_⟩
  · intro x
    rw [hs]
    exact (hjA x (mem_univ x)).2
  · intro x
    change sets (read x) ⊆ C.sets (C.index x) ∧
      sets (read x) ⊆ Metric.closedBall (center (read x)) r
    rw [hs,hp]
    exact ⟨inter_subset_left,inter_subset_right⟩

/-- Compact invariant fibres with analytic closed-miss tests admit an
actual invariant Borel point selection; no Borel hit test is required. -/
theorem invariant_borel_compact_selector
    (E : Setoid X) (hE : AnalyticSet (graphOf E))
    (F : X → Set D) (hFC : ∀ x, IsClosed (F x)) (hFN : ∀ x, (F x).Nonempty)
    (hFI : ∀ x y, E x y → F x = F y)
    (hmiss : ∀ C : Set D, IsClosed C → AnalyticSet {x | ¬ (F x ∩ C).Nonempty}) :
    ∃ s : X → D, Measurable s ∧ (∀ x y, E x y → s x = s y) ∧ ∀ x, s x ∈ F x := by
  classical
  let start : SearchCell E F :=
    ⟨fun _ => univ, fun _ => Classical.choice ‹Nonempty D›, fun _ => 0,
      fun _ => isClosed_univ, measurable_const, fun _ _ _ => rfl,
      fun x => by simpa using hFN x⟩
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let step (n : ℕ) (C : SearchCell E F) :=
    refine_searchCell hE hFI hmiss C (r n) (hr n)
  let S : ℕ → SearchCell E F := Nat.rec start (fun n C => (step n C).choose)
  have hstep (n : ℕ) (x : X) :
      (S (n+1)).sets ((S (n+1)).index x) ⊆ (S n).sets ((S n).index x) ∧
      (S (n+1)).sets ((S (n+1)).index x) ⊆
        Metric.closedBall ((S (n+1)).center ((S (n+1)).index x)) (r n) :=
    (step n (S n)).choose_spec x
  let candidates (x : X) (n : ℕ) := F x ∩ (S n).sets ((S n).index x)
  have hAn (x : X) : (⋂ n, candidates x n).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n
      exact inter_subset_inter_right _ (hstep n x).1
    · intro n
      exact (S n).hits x
    · exact ((hFC x).inter ((S 0).closed _)).isCompact
    · intro n
      exact (hFC x).inter ((S n).closed _)
  let p (x : X) := (hAn x).choose
  let q (n : ℕ) (x : X) := (S (n+1)).center ((S (n+1)).index x)
  have hp (x : X) (n : ℕ) : p x ∈ candidates x n :=
    mem_iInter.mp (hAn x).choose_spec n
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hqLim (x : X) : Tendsto (fun n => q n x) atTop (𝓝 (p x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hr0) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr n).le] at hn
    rw [dist_comm]
    exact ((hstep n x).2 (hp x (n+1)).2).trans_lt hn
  have hq (n : ℕ) : Measurable (q n) :=
    (measurable_of_countable ((S (n+1)).center)).comp ((S (n+1)).meas)
  refine ⟨p,measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr hqLim), ?_, fun x => (hp x 0).1⟩
  intro x y hxy
  apply tendsto_nhds_unique (hqLim x)
  have he (n : ℕ) : q n y = q n x := by
    change (S (n+1)).center ((S (n+1)).index y) = (S (n+1)).center ((S (n+1)).index x)
    rw [(S (n+1)).invariant x y hxy]
  simpa only [he] using hqLim y


/-- Joint point membership in a Vietoris compact is closed. -/
private theorem closed_compacts_incidence {S : Type*} [TopologicalSpace S] [T2Space S] :
    IsClosed {p : S × Compacts S | p.1 ∈ (p.2 : Set S)} := by
  let f : S × Compacts S → Compacts S × Compacts S := fun p => ({p.1}, p.2)
  have hf : Continuous f :=
    (Compacts.continuous_singleton.comp continuous_fst).prodMk continuous_snd
  have h := (Compacts.isOpen_setOfPred_disjoint_coe.preimage hf).isClosed_compl
  convert h using 1
  ext ⟨x,K⟩
  simp [f, Set.disjoint_left]

private abbrev Baire := ℕ → ℕ

omit [Nonempty D] [MeasurableSpace D] [BorelSpace D] in
/-- The finite obstruction is open in compact data. It is a
closed-incidence projection along the compact point coordinate. -/
private theorem finite_compact_miss_open (C : Set D) (hC : IsClosed C)
    (k : Baire → Compacts D) (hk : Continuous k) (n : ℕ) :
    IsOpen {u : Fin n → Baire | ¬ (C ∩ ⋂ j, (k (u j) : Set D)).Nonempty} := by
  let B := {p : D × (Fin n → Baire) | p.1 ∈ C ∧ ∀ j, p.1 ∈ (k (p.2 j) : Set D)}
  have hB : IsClosed B := by
    rw [show B = Prod.fst ⁻¹' C ∩ ⋂ j : Fin n,
        (fun p : D × (Fin n → Baire) => (p.1,k (p.2 j))) ⁻¹'
        {p : D × Compacts D | p.1 ∈ (p.2 : Set D)} by
      ext p
      simp [B]]
    exact (hC.preimage continuous_fst).inter (isClosed_iInter fun j =>
      closed_compacts_incidence.preimage (continuous_fst.prodMk
        (hk.comp ((continuous_apply j).comp continuous_snd))))
  convert (isClosedMap_snd_of_compactSpace B hB).isOpen_compl using 1
  ext u
  simp [B, Set.Nonempty]

variable [PolishSpace X]

/-- Literal finite compact-constraint gluing with an analytic (possibly
uncountable) incidence list and invariant Borel output. The data never
assume an invariant enumeration or a Borel image of the entire fibre. -/
theorem invariant_borel_selector_of_analytic_constraints
    (E : Setoid X) (hE : AnalyticSet (graphOf E))
    (R : Set (X × Compacts D)) (hR : AnalyticSet R)
    (hFinite : ∀ (x : X) (n : ℕ) (u : Fin n → X × Compacts D),
      (∀ i, E x (u i).1 ∧ u i ∈ R) → (⋂ i, ((u i).2 : Set D)).Nonempty) :
    ∃ s : X → D, Measurable s ∧ (∀ x y, E x y → s x = s y) ∧
      ∀ x y K, E x y → (y,K) ∈ R → s x ∈ (K : Set D) := by
  classical
  rw [AnalyticSet] at hR
  rcases hR with hR | ⟨g,hg,hgR⟩
  · exact ⟨fun _ => Classical.choice ‹Nonempty D›, measurable_const,
      fun _ _ _ => rfl, by simp [hR]⟩
  let a (z : Baire) := (g z).1
  let k (z : Baire) := (g z).2
  have ha : Continuous a := continuous_fst.comp hg
  have hk : Continuous k := continuous_snd.comp hg
  let I (x : X) := {z : Baire // E x (a z)}
  let F (x : X) : Set D := ⋂ z : I x, (k z.val : Set D)
  have hF (x : X) (d : D) : d ∈ F x ↔ ∀ z : Baire, E x (a z) → d ∈ (k z : Set D) := by
    simp [F,I,Subtype.forall]
  have hFC (x : X) : IsClosed (F x) :=
    isClosed_iInter fun z => (k z.val).isCompact.isClosed
  have hFN (x : X) : (F x).Nonempty := by
    rw [← univ_inter (F x)]
    apply isCompact_univ.inter_iInter_nonempty _ (fun _ => (k _).isCompact.isClosed)
    intro s
    let e := s.equivFin
    obtain ⟨d,hd⟩ := hFinite x s.card (fun i => g (e.symm i).val.val)
      (fun i => ⟨(e.symm i).val.property, hgR ▸ mem_range_self _⟩)
    refine ⟨d,mem_univ _,mem_iInter.mpr fun z => mem_iInter.mpr fun hz => ?_⟩
    have hd' := mem_iInter.mp hd (e ⟨z,hz⟩)
    simpa [k] using hd'
  have hFI (x y : X) (h : E x y) : F x = F y := by
    ext d
    simp only [hF]
    exact ⟨fun hd z hz => hd z (E.trans h hz), fun hd z hz => hd z (E.trans (E.symm h) hz)⟩
  have hmiss (C : Set D) (hC : IsClosed C) :
      AnalyticSet {x | ¬ (F x ∩ C).Nonempty} := by
    let B (n : ℕ) := {p : X × (Fin n → Baire) |
      (∀ j, E p.1 (a (p.2 j))) ∧ ¬ (C ∩ ⋂ j, (k (p.2 j) : Set D)).Nonempty}
    have hB (n : ℕ) : AnalyticSet (B n) := by
      let G (i : ℕ) : Set (X × (Fin n → Baire)) :=
        if hi : i < n then
          (fun p : X × (Fin n → Baire) => (p.1, a (p.2 ⟨i,hi⟩))) ⁻¹' graphOf E
        else univ
      have hG (i : ℕ) : AnalyticSet (G i) := by
        by_cases hi : i < n
        · simpa [G,hi] using hE.preimage (continuous_fst.prodMk
            (ha.comp ((continuous_apply (A := fun _ : Fin n => Baire) ⟨i,hi⟩).comp continuous_snd)))
        · simpa [G,hi] using
            (isClosed_univ : IsClosed (univ : Set (X × (Fin n → Baire)))).analyticSet
      have hno := (finite_compact_miss_open C hC k hk n).analyticSet_image continuous_id
      rw [Set.image_id] at hno
      have he : B n = (⋂ i : ℕ, G i) ∩ Prod.snd ⁻¹'
          {u : Fin n → Baire | ¬ (C ∩ ⋂ j, (k (u j) : Set D)).Nonempty} := by
        ext p
        simp only [B,mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_preimage]
        apply and_congr_left'
        exact ⟨fun h i => by
          by_cases hi : i < n
          · simpa only [G,dite_eq_left hi,mem_preimage,graphOf,mem_ofPred_eq] using h ⟨i,hi⟩
          · simp [G,hi], fun h j => by
          simpa only [G,dite_eq_left j.isLt,mem_preimage,graphOf,mem_ofPred_eq] using h j.val⟩
      rw [he]
      exact analytic_inter (AnalyticSet.iInter hG) (hno.preimage continuous_snd)
    have h_eq : {x | ¬ (F x ∩ C).Nonempty} = ⋃ n : ℕ, Prod.fst '' B n := by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion]
      constructor
      · intro hx
        have hdis : Disjoint C (⋂ z : I x, (k z.val : Set D)) := by
          rw [Set.disjoint_iff_inter_eq_empty, inter_comm]
          exact Set.not_nonempty_iff_eq_empty.mp hx
        obtain ⟨s,hs⟩ := hC.isCompact.elim_finite_subfamily_closed
          (fun z : I x => (k z.val : Set D)) (fun z => (k z.val).isCompact.isClosed) hdis
        let e := s.equivFin
        let u (j : Fin s.card) : Baire := (e.symm j).val.val
        refine ⟨s.card,⟨(x,u),⟨fun j => (e.symm j).val.property, ?_⟩,rfl⟩⟩
        rintro ⟨d,hd,hi⟩
        exact Set.disjoint_left.mp hs hd (mem_iInter.mpr fun z =>
          mem_iInter.mpr fun hz => by
            have H := mem_iInter.mp hi (e ⟨z,hz⟩)
            simpa [u] using H)
      · rintro ⟨n,⟨⟨y,u⟩,⟨he,hn⟩,rfl⟩⟩ ⟨d,hd,hdC⟩
        exact hn ⟨d,hdC,mem_iInter.mpr fun j => (hF y d).mp hd (u j) (he j)⟩
    rw [h_eq]
    exact AnalyticSet.iUnion fun n => (hB n).image_of_continuous continuous_fst
  obtain ⟨s,hs,hsI,hsF⟩ := invariant_borel_compact_selector E hE F hFC hFN hFI hmiss
  refine ⟨s,hs,hsI,?_⟩
  intro x y K he h
  obtain ⟨z,hz⟩ := show (y,K) ∈ range g from hgR.symm ▸ h
  have hh := (hF x (s x)).mp (hsF x) z
  simpa [a,k,hz] using hh (by simpa [a,hz] using he)


/-- Finite tests on a quotient (sp:glue), including the allowed Borel
activity sets, now a corollary of the analytic-constraint theorem. -/
theorem invariant_borel_selector_of_countable_compact_quotas
    (E : Setoid X) (hE : AnalyticSet (graphOf E))
    (K : ℕ → X → Compacts D) (B : ℕ → Set X)
    (hK : ∀ i, @Measurable X (Compacts D) _ (borel _) (K i))
    (hB : ∀ i, MeasurableSet (B i)) :
    (∃ s : X → D, Measurable s ∧ (∀ x y, E x y → s x = s y) ∧
      ∀ i x, x ∈ B i → s x ∈ (K i x : Set D)) ↔
    ∀ (x : X) (n : ℕ) (u : Fin n → ℕ × X),
      (∀ i, E x (u i).2 ∧ (u i).2 ∈ B (u i).1) →
      (⋂ i, (K (u i).1 (u i).2 : Set D)).Nonempty := by
  constructor
  · rintro ⟨s,_,hsI,hs⟩ x n u hu
    refine ⟨s x,mem_iInter.mpr fun i => ?_⟩
    rw [hsI x (u i).2 (hu i).1]
    exact hs (u i).1 (u i).2 (hu i).2
  · intro hf
    let : MeasurableSpace (Compacts D) := borel _
    have : BorelSpace (Compacts D) := ⟨rfl⟩
    let R : Set (X × Compacts D) := ⋃ i : ℕ, (fun x => (x,K i x)) '' B i
    have hR : AnalyticSet R := AnalyticSet.iUnion fun i =>
      (hB i).analyticSet_image (measurable_id.prodMk (hK i))
    have hfinite (x : X) (n : ℕ) (u : Fin n → X × Compacts D)
        (hu : ∀ i, E x (u i).1 ∧ u i ∈ R) : (⋂ i, ((u i).2 : Set D)).Nonempty := by
      have hi (i : Fin n) : ∃ j, (u i).1 ∈ B j ∧ K j (u i).1 = (u i).2 := by
        obtain ⟨j,⟨y,hy,h⟩⟩ := mem_iUnion.mp (hu i).2
        exact ⟨j,congrArg Prod.fst h ▸ hy,by simp only [← h]⟩
      choose j hj hk using hi
      obtain ⟨p,hp⟩ := hf x n (fun i => (j i,(u i).1)) (fun i => ⟨(hu i).1,hj i⟩)
      exact ⟨p,mem_iInter.mpr fun i => hk i ▸ mem_iInter.mp hp i⟩
    obtain ⟨s,hs,hsI,hsK⟩ := invariant_borel_selector_of_analytic_constraints E hE R hR hfinite
    refine ⟨s,hs,hsI,fun i x hx => ?_⟩
    exact hsK x x (K i x) (E.refl x) (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)


variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [T2Space X] [CompactSpace D] [Nonempty D] [MeasurableSpace D] [BorelSpace D] in
/-- Pull back genuinely analytic compact constraints along a Borel
parameter map, without requiring the map to have closed graph. -/
theorem pullback_analytic_compact_constraints
    (r : Z → X) (hr : Measurable r) (R : Set (X × Compacts D)) (hR : AnalyticSet R) :
    AnalyticSet {p : Z × Compacts D | (r p.1,p.2) ∈ R} := by
  obtain ⟨A,_,_,g,hg,hgr⟩ := analyticSet_iff_exists_polishSpace_range.mp hR
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  let C : Set (Z × A) := {p | r p.1 = (g p.2).1}
  have hC : MeasurableSet C := measurableSet_eq_fun (hr.comp measurable_fst)
    ((continuous_fst.comp hg).measurable.comp measurable_snd)
  let f : Z × A → Z × Compacts D := fun p => (p.1,(g p.2).2)
  have hf : Continuous f := continuous_fst.prodMk ((continuous_snd.comp hg).comp continuous_snd)
  have e : f '' C = {p : Z × Compacts D | (r p.1,p.2) ∈ R} := by
    ext ⟨z,K⟩
    constructor
    · rintro ⟨⟨y,a⟩,h,he⟩
      have h1 : y = z := congrArg Prod.fst he
      have h2 : (g a).2 = K := congrArg Prod.snd he
      change r y = (g a).1 at h
      change (r z,K) ∈ R
      rw [← hgr,← h1,h,← h2]
      exact ⟨a,Prod.eta _⟩
    · intro H
      obtain ⟨a,ha⟩ := show (r z,K) ∈ range g from hgr.symm ▸ H
      have hk : (g a).2 = K := congrArg Prod.snd ha
      exact ⟨(z,a),(congrArg Prod.fst ha).symm,Prod.ext rfl hk⟩
  rw [← e]
  exact hC.analyticSet.image_of_continuous hf

omit [T2Space X] in
/-- The actual local-solvability implication used in geo:t:analyticquota.
Restriction to a Borel homomorphic copy preserves all finite class tests
and yields a Borel invariant choice of the original answer, not just of
a closed surrogate. The fibrewise answer space remains fixed on this copy. -/
theorem analytic_constraints_local_solutions_on_copy
    (P : Setoid X) (L : Setoid Z) (hL : AnalyticSet (graphOf L))
    (r : Z → X) (hr : Measurable r) (hrH : ∀ x y, L x y → P (r x) (r y))
    (R : Set (X × Compacts D)) (hR : AnalyticSet R)
    (hf : ∀ (x : X) (n : ℕ) (u : Fin n → X × Compacts D),
      (∀ i, P x (u i).1 ∧ u i ∈ R) → (⋂ i, ((u i).2 : Set D)).Nonempty) :
    ∃ s : Z → D, Measurable s ∧ (∀ x y, L x y → s x = s y) ∧
      ∀ x K, (r x,K) ∈ R → s x ∈ (K : Set D) := by
  let H : Set (Z × Compacts D) := {p | (r p.1,p.2) ∈ R}
  have hH : AnalyticSet H := pullback_analytic_compact_constraints r hr R hR
  have hfinite (x : Z) (n : ℕ) (u : Fin n → Z × Compacts D)
      (h : ∀ i, L x (u i).1 ∧ u i ∈ H) :
      (⋂ i, ((u i).2 : Set D)).Nonempty := by
    exact hf (r x) n (fun i => (r (u i).1,(u i).2))
      (fun i => ⟨hrH x (u i).1 (h i).1,(h i).2⟩)
  obtain ⟨s,hs,hsI,hsV⟩ := invariant_borel_selector_of_analytic_constraints L hL H hH hfinite
  exact ⟨s,hs,hsI,fun x K hk => hsV x x K (L.refl x) hk⟩


omit [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    [MetricSpace D] [CompactSpace D] [Nonempty D] [MeasurableSpace D] [BorelSpace D]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- Encode any second-countable Hausdorff Borel space by a Borel Cantor
readout. Only injectivity (not a selected inverse) is needed here. -/
theorem exists_measurable_injective_cantor_code
    (U : Type*) [TopologicalSpace U] [SecondCountableTopology U] [T2Space U]
    [MeasurableSpace U] [BorelSpace U] :
    ∃ c : U → (ℕ → Bool), Measurable c ∧ Function.Injective c := by
  classical
  obtain ⟨T,hTc,_,hT⟩ := exists_countable_basis U
  have : Countable T := hTc.to_subtype
  obtain ⟨inj,hj⟩ := exists_injective_nat T
  let c (x : U) (n : ℕ) : Bool := if ∃ V : T, inj V = n ∧ x ∈ V.val then true else false
  have hcm (n : ℕ) : Measurable (fun x => c x n) := by
    have h : MeasurableSet {x | ∃ V : T, inj V = n ∧ x ∈ V.val} := by
      have e : {x : U | ∃ V : T, inj V = n ∧ x ∈ V.val} =
          ⋃ V : T, if inj V = n then V.val else ∅ := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion]
        exact exists_congr fun V => by by_cases h : inj V = n <;> simp [h]
      rw [e]
      exact MeasurableSet.iUnion fun V => by
        by_cases h : inj V = n <;> simp [h,(hT.isOpen V.prop).measurableSet]
    exact measurable_const.ite h measurable_const
  refine ⟨c,measurable_pi_iff.mpr hcm,?_⟩
  intro x y hxy
  by_contra hn
  have hhx : x ∈ ({y} : Set U)ᶜ := by simpa only [mem_compl_iff,mem_singleton_iff] using hn
  obtain ⟨V,hV,hx,hy⟩ := hT.exists_subset_of_mem_open hhx isClosed_singleton.isOpen_compl
  let b : T := ⟨V,hV⟩
  have hb : c x (inj b) = true := ite_eq_left ⟨b,rfl,hx⟩
  have hh : c y (inj b) = true := (congrFun hxy (inj b)).symm.trans hb
  have hxW : ∃ W : T, inj W = inj b ∧ y ∈ W.val := by
    by_contra he
    have hh' : c y (inj b) = false := ite_eq_right he
    rw [hh'] at hh
    cases hh
  obtain ⟨W,hWi,hWy⟩ := hxW
  have hW := hj hWi
  rw [hW] at hWy
  have hy' : y ∈ ({y} : Set U)ᶜ := hy hWy
  exact hy' (mem_singleton _)

omit [T2Space X] in
/-- The forward joint-fibre step of Chapter 13.1.2. Each chosen fibre can
have its own compact answer space; only the countable invariant tuple on
this particular copy is coded. The stated primeness is the actual
Cantor-valued self-reduction hypothesis in the book's starting theorem. -/
theorem common_analytic_compact_solutions_on_joint_copy
    (P : Setoid X) (L : Setoid Z) (hL : AnalyticSet (graphOf L)) [Nonempty Z]
    (r : Z → X) (hr : Measurable r) (hrP : ∀ x y, P (r x) (r y) ↔ L x y)
    (hPrime : ∀ g : Z → (ℕ → Bool), Measurable g →
      (∀ x y, L x y → g x = g y) →
      ∃ a : Z → Z, Measurable a ∧ (∀ x y, L (a x) (a y) ↔ L x y) ∧
        ∀ x y, g (a x) = g (a y))
    (A : ℕ → Type*) [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (R : ∀ i, Set (X × Compacts (A i))) (hR : ∀ i, AnalyticSet (R i))
    (hF : ∀ (i : ℕ) (x : X) (n : ℕ) (u : Fin n → X × Compacts (A i)),
      (∀ j, P x (u j).1 ∧ u j ∈ R i) → (⋂ j, ((u j).2 : Set (A i))).Nonempty) :
    ∃ t : Z → Z, Measurable t ∧ (∀ x y, P (r (t x)) (r (t y)) ↔ L x y) ∧
      ∃ a : ∀ i, A i, ∀ i x K, (r (t x),K) ∈ R i → a i ∈ (K : Set (A i)) := by
  have hs (i : ℕ) := analytic_constraints_local_solutions_on_copy P L hL r hr
    (fun x y => (hrP x y).mpr) (R i) (hR i) (hF i)
  choose s hsM hsI hsF using hs
  choose c hc hi using fun i : ℕ => exists_measurable_injective_cantor_code (A i)
  let read (x : Z) (n : ℕ) : Bool := c n.unpair.1 (s n.unpair.1 x) n.unpair.2
  have hrM : Measurable read := measurable_pi_iff.mpr fun n =>
    (measurable_pi_apply n.unpair.2).comp ((hc n.unpair.1).comp (hsM n.unpair.1))
  have hrI (x y : Z) (hxy : L x y) : read x = read y := by
    funext n
    simp only [read,hsI n.unpair.1 x y hxy]
  obtain ⟨t,ht,htL,htR⟩ := hPrime read hrM hrI
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  refine ⟨t,ht,fun x y => (hrP (t x) (t y)).trans (htL x y),fun i => s i (t z₀),?_⟩
  intro i x K hK
  have e : c i (s i (t z₀)) = c i (s i (t x)) := by
    funext j
    have hr' (z : Z) : read z (Nat.pair i j) = c i (s i z) j := by
      change (fun p : ℕ × ℕ => c p.1 (s p.1 z) p.2) (Nat.unpair (Nat.pair i j)) = _
      rw [Nat.unpair_pair]
    have h := congrFun (htR z₀ x) (Nat.pair i j)
    exact (hr' (t z₀)).symm.trans (h.trans (hr' (t x)))
  change s i (t z₀) ∈ (K : Set (A i))
  rw [(hi i) e]
  exact hsF i (t x) K hK


universe u v w

/-- An answer fibre. No measurable structure across different fibres
is attached to this package, just the canonical Borel structure inside. -/
structure CompactAnswerSpace where
  carrier : Type u
  metric : MetricSpace carrier
  compact : letI := metric; CompactSpace carrier
  nonempty : Nonempty carrier

instance (A : CompactAnswerSpace) : MetricSpace A.carrier := A.metric
instance (A : CompactAnswerSpace) : CompactSpace A.carrier := A.compact
instance (A : CompactAnswerSpace) : Nonempty A.carrier := A.nonempty
instance (A : CompactAnswerSpace) : MeasurableSpace A.carrier := borel _
instance (A : CompactAnswerSpace) : BorelSpace A.carrier := ⟨rfl⟩

variable {Y : ℕ → Type v} (H : ∀ i, Setoid (Y i))
    (f : ∀ i, X → Y i)

/-- A fibrewise analytic family of compact constraints. It uses a common
answer carrier per task only to compare actual fixed answers, never for a
global measurable-variation constraint on fibres. -/
structure AnalyticCompactSystem where
  common : ℕ → Type (max u v)
  A : ∀ i, Quotient (H i) → CompactAnswerSpace.{u}
  value : ∀ i q, (A i q).carrier → common i
  injectiveValue : ∀ i q, Function.Injective (value i q)
  R : ∀ i q, Set (X × Compacts (A i q).carrier)
  analytic : ∀ i q, AnalyticSet (R i q)

/-- The finite tests are always performed with one fixed fibre at a time. -/
def AnalyticCompactSystem.FinitePass (S : AnalyticCompactSystem (X := X) H) (P : Setoid X) : Prop :=
  ∀ (i : ℕ) (q : Quotient (H i)) (x : X) (n : ℕ) (u : Fin n → X × Compacts (S.A i q).carrier),
    Quotient.mk (H i) (f i x) = q →
    (∀ j, P x (u j).1 ∧ Quotient.mk (H i) (f i (u j).1) = q ∧ u j ∈ S.R i q) →
      (⋂ j, ((u j).2 : Set (S.A i q).carrier)).Nonempty

/-- The same answer, as compared in the common carrier, works across
the entire copy. This does not include a fibre condition by definition. -/
def AnalyticCompactSystem.FixedOn (S : AnalyticCompactSystem (X := X) H) (r : Z → X) : Prop :=
  ∃ a : ∀ i, S.common i, ∀ i (x : Z) q, Quotient.mk (H i) (f i (r x)) = q →
    ∃ d : (S.A i q).carrier, S.value i q d = a i ∧
      ∀ K : Compacts (S.A i q).carrier, (r x,K) ∈ S.R i q → d ∈ (K : Set (S.A i q).carrier)

omit [T2Space X] in
/-- Quantified joint-fibre equivalence of the compact analytic part of
Chapter 13.1.2 for a fixed family of Borel observers. The difficult
ordinal criterion for existence of this joint fibre is a separate step. -/
theorem analytic_systems_joint_fibre_iff
    (P : Setoid X) (L : Setoid Z) (hL : AnalyticSet (graphOf L)) [Nonempty Z]
    (hPrime : ∀ g : Z → (ℕ → Bool), Measurable g →
      (∀ x y, L x y → g x = g y) →
      ∃ a : Z → Z, Measurable a ∧ (∀ x y, L (a x) (a y) ↔ L x y) ∧
        ∀ x y, g (a x) = g (a y)) :
    (∃ r : Z → X, Measurable r ∧ (∀ x y, P (r x) (r y) ↔ L x y) ∧
      ∀ i x y, H i (f i (r x)) (f i (r y))) ↔
    ∀ S : AnalyticCompactSystem.{u,_,_} (X := X) H, S.FinitePass H f P →
      ∃ r : Z → X, Measurable r ∧ (∀ x y, P (r x) (r y) ↔ L x y) ∧ S.FixedOn H f r := by
  classical
  constructor
  · rintro ⟨r,hr,hrP,hrH⟩ S hS
    let z₀ : Z := Classical.choice ‹Nonempty Z›
    let q (i : ℕ) := Quotient.mk (H i) (f i (r z₀))
    let A (i : ℕ) := (S.A i (q i)).carrier
    have hq (i : ℕ) (z : Z) : Quotient.mk (H i) (f i (r z)) = q i :=
      Quotient.sound (hrH i z z₀)
    let R (i : ℕ) : Set (Z × Compacts (A i)) := {p | (r p.1,p.2) ∈ S.R i (q i)}
    have hR (i : ℕ) : AnalyticSet (R i) :=
      pullback_analytic_compact_constraints r hr (S.R i (q i)) (S.analytic i (q i))
    have hF (i : ℕ) (z : Z) (n : ℕ) (p : Fin n → Z × Compacts (A i))
        (hp : ∀ j, L z (p j).1 ∧ p j ∈ R i) :
        (⋂ j, ((p j).2 : Set (A i))).Nonempty :=
      hS i (q i) (r z) n (fun j => (r (p j).1,(p j).2)) (hq i z)
        (fun j => ⟨(hrP z (p j).1).mpr (hp j).1,hq i (p j).1,(hp j).2⟩)
    obtain ⟨t,ht,htL,a,ha⟩ := common_analytic_compact_solutions_on_joint_copy
      L L hL (fun z => z) measurable_id (fun _ _ => Iff.rfl) hPrime A R hR hF
    refine ⟨r ∘ t,hr.comp ht,fun x y => (hrP (t x) (t y)).trans (htL x y),?_⟩
    refine ⟨fun i => S.value i (q i) (a i),?_⟩
    intro i x b hb
    have eq : b = q i := hb.symm.trans (hq i (t x))
    clear hb
    subst b
    exact ⟨a i,rfl,fun K hK => ha i x K hK⟩
  · intro h
    let S : AnalyticCompactSystem.{u,_,_} (X := X) H :=
      ⟨fun i => ULift.{u} (Quotient (H i)), fun _ _ => ⟨PUnit, inferInstance, inferInstance,inferInstance⟩,
        fun _ q _ => ⟨q⟩, fun _ _ _ _ _ => Subsingleton.elim _ _,
        fun _ _ => ∅, fun _ _ => analyticSet_empty⟩
    have hS : S.FinitePass H f P := by
      intro i q x n p hx hp
      exact ⟨PUnit.unit, mem_iInter.mpr fun j => False.elim (hp j).2.2⟩
    obtain ⟨r,hr,hrP,a,ha⟩ := h S hS
    refine ⟨r,hr,hrP,?_⟩
    intro i x y
    obtain ⟨_,hx,_⟩ := ha i x _ rfl
    obtain ⟨_,hy,_⟩ := ha i y _ rfl
    apply Quotient.exact
    exact congrArg ULift.down (hx.trans hy.symm)


omit [T2Space X] in
/-- Chapter 13.1.2's equivalence for all observable systems. A Borel
homomorphism into the product is represented by its actual measurable
countable product map and componentwise class preservation. -/
theorem all_analytic_systems_joint_fibre_iff
    [∀ i, MeasurableSpace (Y i)] (P : Setoid X) (L : Setoid Z)
    (hL : AnalyticSet (graphOf L)) [Nonempty Z]
    (hPrime : ∀ g : Z → (ℕ → Bool), Measurable g →
      (∀ x y, L x y → g x = g y) →
      ∃ a : Z → Z, Measurable a ∧ (∀ x y, L (a x) (a y) ↔ L x y) ∧
        ∀ x y, g (a x) = g (a y)) :
    (∀ g : X → (∀ i, Y i), Measurable g →
      (∀ x y, P x y → ∀ i, H i (g x i) (g y i)) →
      ∃ r : Z → X, Measurable r ∧ (∀ x y, P (r x) (r y) ↔ L x y) ∧
          ∀ i x y, H i (g (r x) i) (g (r y) i)) ↔
    (∀ g : X → (∀ i, Y i), Measurable g →
      (∀ x y, P x y → ∀ i, H i (g x i) (g y i)) →
      ∀ S : AnalyticCompactSystem.{u,_,_} (X := X) H,
        S.FinitePass H (fun i x => g x i) P →
          ∃ r : Z → X, Measurable r ∧ (∀ x y, P (r x) (r y) ↔ L x y) ∧
            S.FixedOn H (fun i x => g x i) r) := by
  constructor
  · intro hs g hg hgp
    exact (analytic_systems_joint_fibre_iff H (fun i x => g x i) P L hL hPrime).mp (hs g hg hgp)
  · intro hs g hg hgp
    exact (analytic_systems_joint_fibre_iff H (fun i x => g x i) P L hL hPrime).mpr (hs g hg hgp)


/-- Full printed Lemma 7.3.2 on the actual standard Borel source, with
possibly empty source and answer spaces and no silently chosen topology
or point. An empty packet among the tests enforces nonempty answers when
the source is nonempty. -/
theorem finite_tests_on_standard_borel_quotient
    {T M : Type*} [MeasurableSpace T] [StandardBorelSpace T]
    [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (E : Setoid T) (hE : MeasurableSet (graphOf E))
    (K : ℕ → T → Compacts M) (B : ℕ → Set T)
    (hK : ∀ i, @Measurable T (Compacts M) _ (borel _) (K i))
    (hB : ∀ i, MeasurableSet (B i)) :
    (∃ s : T → M, Measurable s ∧ (∀ x y, E x y → s x = s y) ∧
      ∀ i x, x ∈ B i → s x ∈ (K i x : Set M)) ↔
    ∀ (x : T) (n : ℕ) (u : Fin n → ℕ × T),
      (∀ i, E x (u i).2 ∧ (u i).2 ∈ B (u i).1) →
      (⋂ i, (K (u i).1 (u i).2 : Set M)).Nonempty := by
  constructor
  · rintro ⟨s,_,hsI,hs⟩ x n u hu
    refine ⟨s x,mem_iInter.mpr fun i => ?_⟩
    rw [hsI x (u i).2 (hu i).1]
    exact hs (u i).1 (u i).2 (hu i).2
  · intro hf
    cases isEmpty_or_nonempty T with
    | inl hT =>
      refine ⟨hT.elim, ?_, fun x => hT.elim x, fun _ x => hT.elim x⟩
      intro U _
      have he : (hT.elim : T → M) ⁻¹' U = ∅ := by
        ext x
        exact hT.elim x
      rw [he]
      exact MeasurableSet.empty
    | inr hT =>
      obtain ⟨x⟩ := hT
      obtain ⟨m,_⟩ := hf x 0 Fin.elim0 (fun i => Fin.elim0 i)
      let : Nonempty M := ⟨m⟩
      let := upgradeStandardBorel T
      exact (invariant_borel_selector_of_countable_compact_quotas E hE.analyticSet K B hK hB).mpr hf

end InvariantsUniversality.Transport.AnalyticQuota
