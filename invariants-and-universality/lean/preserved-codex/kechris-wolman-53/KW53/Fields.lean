import PrintedClassHitTestIncidence843
import TauKU

/-! The actual fields in Kechris–Wolman, Invariant uniformization, Problem 5.3. -/
open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.JPCube
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

namespace InvariantsUniversality.KechrisWolman

abbrev Rows := ℕ → Cantor

def E0 (x y : Cantor) : Prop := ∃ m : ℕ, ∀ n ≥ m, x n = y n

def E1 (x y : Rows) : Prop := ∃ m : ℕ, ∀ n ≥ m, x n = y n

def Q (B : Set Cantor) (x y : Cantor) : Prop :=
  ∀ t : Cantor, E0 t x → rawXor t y ∈ B

def P (B : Set Cantor) : Set (Rows × Cantor) :=
  {z | ∃ m : ℕ, ∀ n ≥ m, ¬ Q B (z.1 n) z.2}

def InvariantList (f : Rows → ℕ → Cantor) : Prop :=
  ∀ x x', E1 x x' → range (f x) = range (f x')

/-- The definition from §1.4 allows repetitions and arbitrary reordering. -/
def HasChoice (S : Set (Rows × Cantor)) : Prop :=
  ∃ f : Rows → ℕ → Cantor, Measurable f ∧
    (∀ x n, (x, f x n) ∈ S) ∧ InvariantList f

def InvariantField (S : Set (Rows × Cantor)) : Prop :=
  ∀ x x', E1 x x' → ∀ y, (x,y) ∈ S ↔ (x',y) ∈ S

theorem E1_equivalence : Equivalence E1 := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨m,h⟩
    exact ⟨m, fun n hn => (h n hn).symm⟩
  · rintro _ _ _ ⟨m,h⟩ ⟨k,g⟩
    exact ⟨max m k, fun n hn => (h n (le_of_max_le_left hn)).trans (g n (le_of_max_le_right hn))⟩

theorem E1_borel : MeasurableSet {z : Rows × Rows | E1 z.1 z.2} := by
  simp only [E1, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply n).comp measurable_fst) ((measurable_pi_apply n).comp measurable_snd)

theorem E0_iff_flip (t x : Cantor) : E0 t x ↔ ∃ s : Finset ℕ, t = InvariantsUniversality.JPCube.flip s x := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨(Finset.range m).filter (fun i => t i ≠ x i), ?_⟩
    funext i
    by_cases a : t i = x i
    · simp [InvariantsUniversality.JPCube.flip,a]
    have b : i < m := lt_of_not_ge fun hi => a (h i hi)
    have hm : i ∈ (Finset.range m).filter (fun k => t k ≠ x k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,a⟩
    rw [InvariantsUniversality.JPCube.flip, ite_eq_left hm]
    exact (show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ a
  · rintro ⟨s,rfl⟩
    obtain ⟨m,h⟩ := s.exists_nat_subset_range
    refine ⟨m, fun i hi => ?_⟩
    have a : i ∉ s := fun e => (not_lt_of_ge hi) (Finset.mem_range.mp (h e))
    simp [InvariantsUniversality.JPCube.flip,a]

def core (B : Set Cantor) : Set Cantor := {z | ∀ s : Finset ℕ, InvariantsUniversality.JPCube.flip s z ∈ B}

theorem Q_iff (B : Set Cantor) (x y : Cantor) :
    Q B x y ↔ rawXor x y ∈ core B := by
  have comm (s : Finset ℕ) : rawXor (InvariantsUniversality.JPCube.flip s x) y = InvariantsUniversality.JPCube.flip s (rawXor x y) := by
    funext i
    by_cases h : i ∈ s <;> cases e : x i <;> simp [rawXor,InvariantsUniversality.JPCube.flip,e,h]
  constructor
  · intro h s
    rw [← comm]
    exact h _ ((E0_iff_flip _ _).mpr ⟨s,rfl⟩)
  · intro h t ht
    obtain ⟨s,rfl⟩ := (E0_iff_flip t x).mp ht
    rw [comm]
    exact h s

theorem core_borel {B : Set Cantor} (h : MeasurableSet B) : MeasurableSet (core B) := by
  unfold core
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun s => h.preimage (continuous_flip s).measurable

theorem core_null {B : Set Cantor} (h : fairHaar B = 0) : fairHaar (core B) = 0 := by
  refine measure_mono_null (fun z hz => ?_) h
  have e : InvariantsUniversality.JPCube.flip ∅ z = z := by funext i; simp [InvariantsUniversality.JPCube.flip]
  exact e ▸ hz ∅

theorem core_residual {B : Set Cantor} (h : B ∈ residual Cantor) :
    core B ∈ residual Cantor := by
  change ∀ᶠ z in residual Cantor, ∀ s : Finset ℕ, InvariantsUniversality.JPCube.flip s z ∈ B
  exact eventually_countable_forall.mpr fun s =>
    tendsto_residual_of_isOpenMap (flipHomeomorph s).continuous (flipHomeomorph s).isOpenMap h

theorem P_borel {B : Set Cantor} (hb : MeasurableSet B) : MeasurableSet (P B) := by
  simp only [P, ofPred_exists, ofPred_forall, Q_iff]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ?_
  have g : Continuous (fun p : Rows × Cantor => (p.1 n, p.2)) :=
    ((continuous_apply n).comp continuous_fst).prodMk continuous_snd
  exact ((core_borel hb).preimage (rawXor_cont.comp g).measurable).compl

theorem P_invariant (B : Set Cantor) : InvariantField (P B) := by
  rintro x x' ⟨k,h⟩ y
  constructor
  · rintro ⟨m,g⟩
    refine ⟨max k m, fun n hn => ?_⟩
    change ¬ Q B (x' n) y
    rw [← h n (le_of_max_le_left hn)]
    exact g n (le_of_max_le_right hn)
  · rintro ⟨m,g⟩
    refine ⟨max k m, fun n hn => ?_⟩
    change ¬ Q B (x n) y
    rw [h n (le_of_max_le_left hn)]
    exact g n (le_of_max_le_right hn)

theorem xor_ae (a : Cantor) : Tendsto (rawXor a) (ae fairHaar) (ae fairHaar) := by
  have h : MeasurePreserving (rawXor a) fairHaar fairHaar :=
    ⟨(rawXor_translate_cont a).measurable, fairHaar_translate a⟩
  exact h.quasiMeasurePreserving.tendsto_ae

theorem xor_residual (a : Cantor) :
    Tendsto (rawXor a) (residual Cantor) (residual Cantor) := by
  obtain ⟨e,he⟩ := rawXor_homeomorph a
  rw [← he]
  exact tendsto_residual_of_isOpenMap e.continuous e.isOpenMap

theorem null_compl_ae {S : Set Cantor} (h : fairHaar S = 0) :
    ∀ᵐ z ∂fairHaar, z ∉ S := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using h

private theorem avoid (L : Filter Cantor) [CountableInterFilter L]
    (trans : ∀ a, Tendsto (rawXor a) L L)
    {B : Set Cantor} (hn : (core B)ᶜ ∈ L) (x : Rows) :
    {y | (x,y) ∈ P B} ∈ L := by
  have a : ∀ᶠ y in L, ∀ n, rawXor (x n) y ∈ (core B)ᶜ :=
    eventually_countable_forall.mpr fun n => trans (x n) hn
  exact mem_of_superset a fun y hy =>
    ⟨0, fun n _ q => hy n ((Q_iff B (x n) y).mp q)⟩

theorem P_conull {B : Set Cantor} (h : fairHaar B = 0) (x : Rows) :
    {y | (x,y) ∈ P B} ∈ ae fairHaar :=
  avoid (ae fairHaar) xor_ae (B := B) (null_compl_ae (core_null h)) x

theorem P_compl_residual {B : Set Cantor} (h : B ∈ residual Cantor) (x : Rows) :
    ∀ᶠ y in residual Cantor, (x,y) ∈ (P B)ᶜ := by
  have a : ∀ᶠ y in residual Cantor, ∀ n, rawXor (x n) y ∈ core B :=
    eventually_countable_forall.mpr fun n => xor_residual (x n) (core_residual h)
  refine a.mono fun y hy => ?_
  rintro ⟨m,g⟩
  exact g m le_rfl ((Q_iff _ _ _).mpr (hy m))

theorem dense_null_Gδ_exists :
    ∃ B : Set Cantor, Dense B ∧ IsGδ B ∧ fairHaar B = 0 := by
  choose U ho hd hb using fun n : ℕ =>
    dense_open_budget (n : ℝ≥0∞)⁻¹ (by simp)
  refine ⟨⋂ n, U n, dense_iInter_of_isOpen ho hd, IsGδ.iInter fun n => (ho n).isGδ, ?_⟩
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
  exact (not_lt_of_ge ((measure_mono (iInter_subset U n)).trans (hb n))) hn

end InvariantsUniversality.KechrisWolman

