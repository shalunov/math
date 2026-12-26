import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.ProjIcc

/-!
# Binary fibers and continuous tests on the usual real line

The topological steps at the end of §13.B.1. All closed-set arguments take place
in the ambient Cantor space, including when the particular closed set is empty.
-/
noncomputable section
open Set

namespace IU13B.Line

abbrev Tape := ℕ → Bool
abbrev UnitSeg := Icc (0 : ℝ) 1

def digit (x : Tape) (n : ℕ) : Fin 2 := if x n then 1 else 0

/-- Binary expansion, with both codes retained at each interior dyadic. -/
def binary (x : Tape) : UnitSeg :=
  ⟨Real.ofDigits (digit x), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

theorem continuous_binary : Continuous binary := by
  have hc : Continuous digit := by
    refine continuous_pi fun i => ?_
    exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : Fin 2) else 0)).comp
      (continuous_apply i)
  exact (Real.continuous_ofDigits.comp hc).subtype_mk _

/-- At 1 take the all-ones expansion. Below 1 use the floor convention. -/
def selector (x : UnitSeg) (i : ℕ) : Bool :=
  if x.val = 1 then true else decide (Real.digits x.val 2 i = 1)

theorem measurable_selector : Measurable selector := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Measurable.ite (measurable_subtype_coe (measurableSet_singleton (1 : ℝ)))
    measurable_const ?_
  have h : Measurable (fun x : UnitSeg => x.val * (↑(2 : ℕ) : ℝ) ^ (i + 1)) :=
    (continuous_subtype_val.mul continuous_const).measurable
  exact (measurable_of_countable (fun m : ℕ => decide (Fin.ofNat 2 m = 1))).comp h.nat_floor

theorem binary_selector (x : UnitSeg) : binary (selector x) = x := by
  apply Subtype.ext
  change Real.ofDigits (digit (selector x)) = x.val
  by_cases h : x.val = 1
  · have hd : digit (selector x) = fun _ => Fin.last 1 := by
      funext i
      simp only [digit, selector, h, ite_true]
      rfl
    rw [hd, Real.ofDigits_const_last_eq_one, h]
  · have hd : digit (selector x) = Real.digits x.val 2 := by
      funext i
      simp only [digit, selector, ite_eq_right h, decide_eq_true_eq]
      generalize Real.digits x.val 2 i = d
      split <;> omega
    rw [hd]
    exact Real.ofDigits_digits (by decide) ⟨x.property.1, lt_of_le_of_ne x.property.2 h⟩

theorem binary_surjective : Function.Surjective binary := fun t => ⟨selector t, binary_selector t⟩

private theorem bits_of_one (x : Tape) (h : Real.ofDigits (digit x) = 1) (i : ℕ) :
    x i = true := by
  by_contra hn
  have upper (j : ℕ) :
      Real.ofDigitsTerm (digit x) j ≤ Real.ofDigitsTerm (fun _ => Fin.last 1) j := by
    have hle : ((digit x j).val : ℝ) ≤ ((Fin.last 1).val : ℝ) := by
      exact_mod_cast (show (digit x j).val ≤ (Fin.last 1).val by simp [digit]; split <;> decide)
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have strict : Real.ofDigitsTerm (digit x) i < Real.ofDigitsTerm (fun _ => Fin.last 1) i := by
    simp [Real.ofDigitsTerm, digit, hn]
  have lt : Real.ofDigits (digit x) < Real.ofDigits (fun _ => Fin.last 1) :=
    Summable.tsum_lt_tsum upper strict Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm
  rw [h, Real.ofDigits_const_last_eq_one] at lt
  exact lt_irrefl _ lt

private theorem bits_of_zero (x : Tape) (h : Real.ofDigits (digit x) = 0) (i : ℕ) :
    x i = false := by
  by_contra hn
  have hi : x i = true := by cases hxi : x i <;> simp_all
  have hs : Real.ofDigitsTerm (digit x) i ≤ Real.ofDigits (digit x) :=
    Real.summable_ofDigitsTerm.le_tsum i (fun _ _ => Real.ofDigitsTerm_nonneg)
  have hp : 0 < Real.ofDigitsTerm (digit x) i := by
    simp [Real.ofDigitsTerm, digit, hi]
  exact (not_lt_of_ge hs) (h.symm ▸ hp)

private theorem after_split {x y : Tape} {n : ℕ} (prev : ∀ i < n, x i = y i)
    (hx : x n = false) (hy : y n = true) (he : binary x = binary y) :
    (∀ k ≥ n + 1, x k = true) ∧ (∀ k ≥ n + 1, y k = false) := by
  have eq : Real.ofDigits (digit x) = Real.ofDigits (digit y) := congrArg Subtype.val he
  rw [Real.ofDigits_eq_sum_add_ofDigits (digit x) (n + 1),
    Real.ofDigits_eq_sum_add_ofDigits (digit y) (n + 1),
    Finset.sum_range_succ, Finset.sum_range_succ] at eq
  have es : ∑ i ∈ Finset.range n, Real.ofDigitsTerm (digit x) i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (digit y) i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [Real.ofDigitsTerm, digit, prev i (Finset.mem_range.mp hi)]
  rw [es, add_assoc, add_assoc, add_right_inj] at eq
  let u : Tape := fun i => x (i + (n + 1))
  let v : Tape := fun i => y (i + (n + 1))
  let w : ℝ := ((↑(2 : ℕ) : ℝ) ^ (n + 1))⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hxy : Real.ofDigits (digit u) = 1 + Real.ofDigits (digit v) := by
    apply mul_left_cancel₀ hw.ne'
    rw [mul_add, mul_one]
    have ex : Real.ofDigitsTerm (digit x) n = 0 := by simp [Real.ofDigitsTerm, digit, hx]
    have ey : Real.ofDigitsTerm (digit y) n = w := by simp [Real.ofDigitsTerm, digit, hy, w]
    rw [ex, zero_add, ey] at eq
    exact eq
  have hu := Real.ofDigits_le_one (digit u)
  have hv := Real.ofDigits_nonneg (digit v)
  have ho : Real.ofDigits (digit u) = 1 := by linarith
  have hz : Real.ofDigits (digit v) = 0 := by linarith
  constructor
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact bits_of_one u ho m
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact bits_of_zero v hz m

/-- Every point in a nontrivial binary fiber is eventually constant. -/
theorem binary_fiber {x y : Tape} (h : binary x = binary y) (hne : x ≠ y) :
    (∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d) ∧
    (∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, y k = d) := by
  have diff : ∃ n, x n ≠ y n := Function.ne_iff.mp hne
  let n := Nat.find diff
  have hd : x n ≠ y n := Nat.find_spec diff
  have prev : ∀ i < n, x i = y i := fun i hi => not_not.mp (Nat.find_min diff hi)
  cases hx : x n <;> cases hy : y n
  · exact (hd (hx.trans hy.symm)).elim
  · have ht := after_split prev hx hy h
    exact ⟨⟨n + 1, true, ht.1⟩, ⟨n + 1, false, ht.2⟩⟩
  · have ht := after_split (fun i hi => (prev i hi).symm) hy hx h.symm
    exact ⟨⟨n + 1, false, ht.2⟩, ⟨n + 1, true, ht.1⟩⟩
  · exact (hd (hx.trans hy.symm)).elim

/-- Descend the output along the quotient of the compact domain, then extend
the resulting real-valued map and project its values back to the interval. -/
theorem extend_on_closed (K : Set Tape) (hK : IsClosed K) (g : Tape → Tape)
    (hg : ContinuousOn g K)
    (hE : ∀ x ∈ K, (∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d) → g x = fun _ => false) :
    ∃ h : UnitSeg → UnitSeg, Continuous h ∧ ∀ x ∈ K, h (binary x) = binary (g x) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let U := binary '' K
  let p : K → U := fun x => ⟨binary x.val, x.val, x.property, rfl⟩
  have hp : Continuous p :=
    (continuous_binary.comp continuous_subtype_val).subtype_mk _
  have ps : Function.Surjective p := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have const (x y : K) (h : p x = p y) : g x.val = g y.val := by
    by_cases he : x.val = y.val
    · rw [he]
    have e := binary_fiber (congrArg Subtype.val h : binary x.val = binary y.val) he
    rw [hE _ x.property e.1, hE _ y.property e.2]
  have pq := Topology.IsQuotientMap.of_surjective_continuous ps hp
  choose s hs using ps
  let f : U → ℝ := fun y => (binary (g (s y).val)).val
  have fe (x : K) : f (p x) = (binary (g x.val)).val := by
    unfold f
    rw [const _ _ (hs (p x))]
  have fc : Continuous f := by
    apply pq.continuous_iff.mpr
    rw [show f ∘ p = fun x : K => (binary (g x.val)).val from funext fe]
    exact continuous_subtype_val.comp (continuous_binary.comp hg.domRestrict)
  have hu : IsClosed U := (hK.isCompact.image continuous_binary).isClosed
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hu (⟨f, fc⟩ : C(U, ℝ))
  refine ⟨fun y => projIcc 0 1 zero_le_one (F y), continuous_projIcc.comp F.continuous, ?_⟩
  intro x hx
  have e : F (binary x) = f (p ⟨x, hx⟩) := DFunLike.congr_fun hF (p ⟨x, hx⟩)
  dsimp only
  rw [e, fe]
  exact projIcc_of_mem zero_le_one (binary (g x)).property

/-- The preimage need only be Borel along continuous interval graphs. -/
theorem graph_trace (A : Set (UnitSeg × UnitSeg))
    (test : ∀ h : UnitSeg → UnitSeg, Continuous h → MeasurableSet {x | (x, h x) ∈ A})
    (K : Set Tape) (hK : IsClosed K) (g : Tape → Tape) (hg : ContinuousOn g K)
    (hE : ∀ x ∈ K, (∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d) → g x = fun _ => false) :
    MeasurableSet {x | x ∈ K ∧ (binary x, binary (g x)) ∈ A} := by
  obtain ⟨h, ch, e⟩ := extend_on_closed K hK g hg hE
  have me := hK.measurableSet.inter (continuous_binary.measurable (test h ch))
  convert me using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  exact and_congr_right fun hx => by rw [e x hx]

/-- Recover a Borel set on the square from the Borel binary pullback. -/
theorem of_binary_preimage (A : Set (UnitSeg × UnitSeg))
    (h : MeasurableSet {p : Tape × Tape | (binary p.1, binary p.2) ∈ A}) :
    MeasurableSet A := by
  have m := ((measurable_selector.comp measurable_fst).prodMk
    (measurable_selector.comp measurable_snd))
  simpa [preimage, binary_selector, Function.comp_def] using m h

/-- Exhaust the plane by the squares with radius n + 1. -/
def expand (n : ℕ) (x : UnitSeg) : ℝ := 2 * ((n : ℝ) + 1) * x.val - ((n : ℝ) + 1)

/-- The inverse on the square, clamped to [0,1] everywhere else. -/
def shrink (n : ℕ) (x : ℝ) : UnitSeg :=
  projIcc 0 1 zero_le_one ((x + ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)))

theorem continuous_expand (n : ℕ) : Continuous (expand n) :=
  (continuous_const.mul continuous_subtype_val).sub continuous_const

theorem continuous_shrink (n : ℕ) : Continuous (shrink n) :=
  continuous_projIcc.comp ((continuous_id.add continuous_const).div_const _)

theorem shrink_expand (n : ℕ) (x : UnitSeg) : shrink n (expand n x) = x := by
  have hp : (2 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  unfold shrink expand
  rw [sub_add_cancel, mul_div_cancel_left₀ _ hp]
  exact projIcc_of_mem zero_le_one x.property

theorem expand_shrink (n : ℕ) (x : ℝ) (hx : |x| ≤ (n : ℝ) + 1) :
    expand n (shrink n x) = x := by
  have hp : 0 < 2 * ((n : ℝ) + 1) := by positivity
  have h : (x + ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [(abs_le.mp hx).1]) hp.le
    · rw [div_le_iff₀ hp]
      linarith [(abs_le.mp hx).2]
  unfold shrink expand
  rw [projIcc_of_mem zero_le_one h]
  dsimp only
  rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel_right]

def square (A : Set (ℝ × ℝ)) (n : ℕ) : Set (UnitSeg × UnitSeg) :=
  {p | (expand n p.1, expand n p.2) ∈ A}

theorem square_sections (A : Set (ℝ × ℝ))
    (h : ∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A}) (n : ℕ) (x : UnitSeg) :
    MeasurableSet {y | (x, y) ∈ square A n} :=
  (continuous_expand n).measurable (h (expand n x))

theorem square_test (A : Set (ℝ × ℝ))
    (h : ∀ f : ℝ → ℝ, Continuous f → MeasurableSet {x | (x, f x) ∈ A})
    (n : ℕ) (g : UnitSeg → UnitSeg) (hg : Continuous g) :
    MeasurableSet {x | (x, g x) ∈ square A n} := by
  have ht := (continuous_expand n).measurable (h (fun x => expand n (g (shrink n x)))
    ((continuous_expand n).comp (hg.comp (continuous_shrink n))))
  simpa [preimage, square, shrink_expand] using ht

theorem of_squares (A : Set (ℝ × ℝ)) (h : ∀ n, MeasurableSet (square A n)) :
    MeasurableSet A := by
  let pieces := fun n : ℕ => {p : ℝ × ℝ | max |p.1| |p.2| ≤ (n : ℝ) + 1} ∩
    (fun p : ℝ × ℝ => (shrink n p.1, shrink n p.2)) ⁻¹' square A n
  have eq : A = ⋃ n, pieces n := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| |p.2|)
      have hn' : max |p.1| |p.2| ≤ (n : ℝ) + 1 := by linarith
      refine ⟨n, hn', ?_⟩
      change (expand n (shrink n p.1), expand n (shrink n p.2)) ∈ A
      rw [expand_shrink n _ (max_le_iff.mp hn').1, expand_shrink n _ (max_le_iff.mp hn').2]
      exact hp
    · rintro ⟨n, (hn : max |p.1| |p.2| ≤ (n : ℝ) + 1), hp⟩
      change (expand n (shrink n p.1), expand n (shrink n p.2)) ∈ A at hp
      rw [expand_shrink n _ (max_le_iff.mp hn).1, expand_shrink n _ (max_le_iff.mp hn).2] at hp
      exact hp
  rw [eq]
  refine MeasurableSet.iUnion fun n => ?_
  have c : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) :=
    continuous_fst.abs.max continuous_snd.abs
  exact (isClosed_le c continuous_const).measurableSet.inter
    ((((continuous_shrink n).comp continuous_fst).prodMk
      ((continuous_shrink n).comp continuous_snd)).measurable (h n))

/-- Pull the given real set to the full product of binary spaces. -/
def realPull (A : Set (ℝ × ℝ)) (n : ℕ) : Set (Tape × Tape) :=
  {p | (binary p.1, binary p.2) ∈ square A n}

theorem realPull_sections (A : Set (ℝ × ℝ))
    (h : ∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A}) (n : ℕ) (x : Tape) :
    MeasurableSet {y | (x, y) ∈ realPull A n} :=
  continuous_binary.measurable (square_sections A h n (binary x))

theorem realPull_trace (A : Set (ℝ × ℝ))
    (h : ∀ f : ℝ → ℝ, Continuous f → MeasurableSet {x | (x, f x) ∈ A})
    (n : ℕ) (K : Set Tape) (hK : IsClosed K) (g : Tape → Tape) (hg : ContinuousOn g K)
    (hE : ∀ x ∈ K, (∃ i : ℕ, ∃ d : Bool, ∀ k ≥ i, x k = d) → g x = fun _ => false) :
    MeasurableSet {x | x ∈ K ∧ (x, g x) ∈ realPull A n} :=
  graph_trace (square A n) (square_test A h n) K hK g hg hE

theorem of_realPull (A : Set (ℝ × ℝ)) (h : ∀ n, MeasurableSet (realPull A n)) :
    MeasurableSet A :=
  of_squares A fun n => of_binary_preimage _ (h n)

theorem E_countable :
    {x : Tape | ∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d}.Countable := by
  let build : (Σ n : ℕ, (Fin n → Bool) × Bool) → Tape :=
    fun p i => if h : i < p.1 then p.2.1 ⟨i, h⟩ else p.2.2
  apply (countable_range build).mono
  rintro x ⟨n, d, hd⟩
  refine ⟨⟨n, fun i => x i.val, d⟩, ?_⟩
  funext i
  by_cases hi : i < n
  · simp [build, hi]
  · simp [build, hi, hd i (le_of_not_gt hi)]

/-- Restore the missing fibers above the countably many fixed inputs. -/
theorem of_free (A : Set (Tape × Tape))
    (hs : ∀ x : Tape, MeasurableSet {y | (x, y) ∈ A})
    (h : MeasurableSet {p ∈ A | ¬ ∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, p.1 k = d}) :
    MeasurableSet A := by
  let E := {x : Tape | ∃ n : ℕ, ∃ d : Bool, ∀ k ≥ n, x k = d}
  have e : A = {p ∈ A | p.1 ∉ E} ∪ ⋃ x ∈ E, {x} ×ˢ {y | (x, y) ∈ A} := by
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · intro hp
      by_cases hx : p.1 ∈ E
      · exact Or.inr ⟨p.1, hx, rfl, hp⟩
      · exact Or.inl ⟨hp, hx⟩
    · rintro (⟨hp, _⟩ | ⟨x, _, he, hp⟩)
      · exact hp
      · rw [← he] at hp
        exact hp
  rw [e]
  exact h.union (MeasurableSet.biUnion E_countable fun x _ =>
    (measurableSet_singleton x).prod (hs x))

/-- The union of closed-piece tests gives one Borel set on Cantor space
whose old-input trace is exactly the desired old-input trace. -/
theorem realPull_oldTrace (A : Set (ℝ × ℝ))
    (h : ∀ f : ℝ → ℝ, Continuous f → MeasurableSet {x | (x, f x) ∈ A})
    (n : ℕ) (old : Set Tape) (K : ℕ → Set Tape) (g : Tape → Tape)
    (hc : ∀ j, IsClosed (K j)) (hg : ∀ j, ContinuousOn g (K j))
    (hE : ∀ x : Tape, (∃ i : ℕ, ∃ d : Bool, ∀ k ≥ i, x k = d) → g x = fun _ => false)
    (cover : ∀ x ∈ old, ∃ j, x ∈ K j) :
    ∃ T : Set Tape, MeasurableSet T ∧ ∀ x ∈ old, (x ∈ T ↔ (x, g x) ∈ realPull A n) := by
  refine ⟨⋃ j, {x | x ∈ K j ∧ (x, g x) ∈ realPull A n}, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun j => realPull_trace A h n (K j) (hc j) g (hg j)
      (fun x _ => hE x)
  · intro x hx
    rw [mem_iUnion]
    obtain ⟨j, hj⟩ := cover x hx
    exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨j, hj, hp⟩⟩

/-- On a piece K intersected with the agreement locus, both the locus and
its further intersection with the pulled-back relation are Borel. -/
theorem realPull_agreement {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (A : Set (ℝ × ℝ))
    (h : ∀ f : ℝ → ℝ, Continuous f → MeasurableSet {x | (x, f x) ∈ A})
    (n : ℕ) (K : Set Tape) (hK : IsClosed K) (g : Tape → Tape) (hg : ContinuousOn g K)
    (hE : ∀ x ∈ K, (∃ i : ℕ, ∃ d : Bool, ∀ k ≥ i, x k = d) → g x = fun _ => false)
    (u v : X → Tape) (hu : Continuous u) (hv : Continuous v) :
    IsClosed {z | u z ∈ K ∧ v z = g (u z)} ∧
    MeasurableSet {z | (u z ∈ K ∧ v z = g (u z)) ∧ (u z, v z) ∈ realPull A n} := by
  have c : IsClosed {z | u z ∈ K ∧ v z = g (u z)} :=
    (hK.preimage hu).isClosed_eq hv.continuousOn
      (hg.comp hu.continuousOn (fun _ hz => hz))
  refine ⟨c, ?_⟩
  have m := c.measurableSet.inter (hu.measurable (realPull_trace A h n K hK g hg hE))
  convert m using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
  exact and_congr_right fun hz => by rw [hz.2, and_iff_right hz.1]

end IU13B.Line
end
