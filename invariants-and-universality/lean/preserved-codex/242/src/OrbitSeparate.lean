import PowerDefs
import Mathlib.Data.Nat.Pairing

/-! §2.4.2, lines 999–1004. Countable separation and invariant Borel enlargement.

We prove countable separation directly on the given space. This extends the
cylinder argument of Mathlib's `measurablySeparable_range_of_disjoint` by
interleaving countably many witnesses in one Baire sequence. At a given
split only one member of the family changes.
-/

namespace InvariantsUniversality.ThirdOrbit

open Set Function MeasureTheory TopologicalSpace PiNat
open scoped Classical

universe u

private abbrev Tape := ℕ → ℕ

/-- A property that holds on some initial cylinder of each branch, and passes
from all immediate subcylinders to the parent, holds at the root. -/
private theorem cylinder_induction (Q : Set Tape → Prop)
    (bar : ∀ w : Tape, ∃ n, Q (cylinder w n))
    (join : ∀ (w : Tape) n, (∀ d, Q (cylinder (update w n d) (n+1))) →
      Q (cylinder w n)) : Q univ := by
  by_contra root
  let Bad (n : ℕ) := {w : Tape // ¬Q (cylinder w n)}
  have step (n : ℕ) (w : Bad n) : ∃ v : Bad (n+1), v.val ∈ cylinder w.val n := by
    obtain ⟨d, hd⟩ := not_forall.mp (mt (join w.val n) w.property)
    exact ⟨⟨update w.val n d, hd⟩, update_mem_cylinder _ _ _⟩
  choose next hn using step
  let path : (n : ℕ) → Bad n := Nat.rec (motive := Bad)
    ⟨fun _ => 0, by simpa only [cylinder_zero] using root⟩ next
  let w : Tape := fun i => (path (i+1)).val i
  obtain ⟨n, h⟩ := bar w
  have hmem : w ∈ cylinder (path n).val n := by
    clear h
    intro i hi
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hle ih => exact ih.trans ((hn n (path n)) i hle).symm
  exact (path n).property (mem_cylinder_iff_eq.mp hmem ▸ h)

variable {X : Type u} [MeasurableSpace X]

/-- Borel supersets with empty intersection. -/
private def Separated (S : ℕ → Set X) : Prop :=
  ∃ B : ℕ → Set X, (∀ i, MeasurableSet (B i)) ∧ (∀ i, S i ⊆ B i) ∧
    ∀ x, ∃ i, x ∉ B i

/-- Only the k-th image may split. Take a union there and intersections elsewhere. -/
private theorem merge (S : ℕ → Set X) (T : ℕ → ℕ → Set X) (k : ℕ)
    (affected : S k ⊆ ⋃ d, T d k) (fixed : ∀ i, i ≠ k → ∀ d, S i ⊆ T d i)
    (h : ∀ d, Separated (T d)) : Separated S := by
  choose B mb sub omitPoint using h
  let C (i : ℕ) := if i = k then ⋃ d, B d i else ⋂ d, B d i
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    unfold C
    split
    · exact MeasurableSet.iUnion fun d => mb d i
    · exact MeasurableSet.iInter fun d => mb d i
  · intro i
    unfold C
    split
    · subst i
      exact affected.trans (iUnion_mono fun d => sub d k)
    · next hi => exact subset_iInter fun d => (fixed i hi d).trans (sub d i)
  · intro x
    by_contra! hx
    obtain ⟨d, hd⟩ := mem_iUnion.mp (show x ∈ ⋃ d, B d k by simpa [C] using hx k)
    obtain ⟨i, hi⟩ := omitPoint d x
    by_cases e : i = k
    · exact hi (e.symm ▸ hd)
    · exact hi (mem_iInter.mp (show x ∈ ⋂ a, B a i by simpa [C, e] using hx i) d)

private def row (i : ℕ) (w : Tape) : Tape := fun j => w (Nat.pair i j)

private theorem separate_rows (f : ℕ → Tape → X)
    (bar : ∀ w : Tape, ∃ n, Separated (fun i => (f i ∘ row i) '' cylinder w n)) :
    Separated (fun i => range (f i)) := by
  let Q := fun U : Set Tape => Separated (fun i => (f i ∘ row i) '' U)
  have join (w : Tape) (n : ℕ) (h : ∀ d, Q (cylinder (update w n d) (n+1))) :
      Q (cylinder w n) := by
    apply merge _ (fun d i => (f i ∘ row i) '' cylinder (update w n d) (n+1))
      (Nat.unpair n).1 _ _ h
    · rw [← image_iUnion, iUnion_cylinder_update (E := fun _ => ℕ) w n]
    · intro i hi d
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨update z n d, ?_, ?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
        · simp
        · simp [lt.ne, hz j lt]
      · apply congrArg (f i)
        funext j
        apply update_of_ne
        intro e
        exact hi (by rw [← e, Nat.unpair_pair])
  have hs := cylinder_induction Q bar join
  have sur (i : ℕ) : Surjective (row i) := by
    intro z
    exact ⟨fun n => z (Nat.unpair n).2, by funext j; simp [row]⟩
  simpa only [Q, image_univ, Surjective.range_comp (sur _)] using hs

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

omit [MeasurableSpace X] [PolishSpace X] [BorelSpace X] in
private theorem continuity_cylinder (w : Tape) {g : Tape → X} (cg : Continuous g)
    {V : Set X} (hv : IsOpen V) (hw : g w ∈ V) : ∃ n, g '' cylinder w n ⊆ V := by
  obtain ⟨_, ⟨z, n, rfl⟩, h, hs⟩ :=
    (isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show w ∈ g ⁻¹' V from hw) (hv.preimage cg)
  exact ⟨n, image_subset_iff.mpr (by rw [mem_cylinder_iff_eq.mp h]; exact hs)⟩

/-- Distinct outputs at any two indices yield separation on a finite cylinder. -/
private theorem branch_separation (g : ℕ → Tape → X) (cg : ∀ i, Continuous (g i))
    (w : Tape) (k : ℕ) (ne : g 0 w ≠ g k w) :
    ∃ n, Separated (fun i => g i '' cylinder w n) := by
  have hk : k ≠ 0 := by rintro rfl; exact ne rfl
  obtain ⟨U, V, hu, hv, h0, h1, dis⟩ := t2_separation ne
  obtain ⟨m, hm⟩ := continuity_cylinder w (cg 0) hu h0
  obtain ⟨n, hn⟩ := continuity_cylinder w (cg k) hv h1
  let B (i : ℕ) := if i = 0 then U else if i = k then V else univ
  refine ⟨max m n, B, ?_, ?_, ?_⟩
  · intro i
    unfold B
    split_ifs
    · exact hu.measurableSet
    · exact hv.measurableSet
    · exact MeasurableSet.univ
  · intro i
    unfold B
    split_ifs with hi hi'
    · subst i
      exact (image_mono (cylinder_anti w (le_max_left _ _))).trans hm
    · subst i
      exact (image_mono (cylinder_anti w (le_max_right _ _))).trans hn
    · exact subset_univ _
  · intro x
    by_cases hx : x ∈ U
    · exact ⟨k, by simpa [B, hk] using disjoint_left.mp dis hx⟩
    · exact ⟨0, by simpa [B] using hx⟩

private theorem novikov (S : ℕ → Set X) (a : ∀ i, AnalyticSet (S i))
    (h : ∀ x, ∃ i, x ∉ S i) : Separated S := by
  by_cases hem : ∃ i, S i = ∅
  · obtain ⟨k, hk⟩ := hem
    refine ⟨fun i => if i = k then ∅ else univ, ?_, ?_, fun x => ⟨k, by simp⟩⟩
    · intro i
      by_cases hi : i = k <;> simp [hi]
    · intro i
      by_cases hi : i = k <;> simp [hi, hk]
  have ranges (i : ℕ) : ∃ f : Tape → X, Continuous f ∧ range f = S i := by
    have ai := a i
    rw [AnalyticSet] at ai
    exact ai.resolve_left fun he => hem ⟨i, he⟩
  choose f cf hf using ranges
  rw [← funext hf]
  apply separate_rows f
  intro w
  obtain ⟨k, hk⟩ := h (f 0 (row 0 w))
  have ne : f 0 (row 0 w) ≠ f k (row k w) := by
    intro he
    apply hk
    rw [← hf k, he]
    exact mem_range_self _
  exact branch_separation (fun i => f i ∘ row i)
    (fun i => (cf i).comp (continuous_pi fun j => continuous_apply (Nat.pair i j))) w k ne

/-- Novikov separation in its dual, coanalytic-cover form. -/
theorem borel_refinement (A : ℕ → Set X) (a : ∀ k, AnalyticSet (A k)ᶜ)
    (cov : ∀ x, ∃ k, x ∈ A k) :
    ∃ B : ℕ → Set X, (∀ k, MeasurableSet (B k)) ∧ (∀ k, B k ⊆ A k) ∧
      ∀ x, ∃ k, x ∈ B k := by
  obtain ⟨B, mb, sub, hb⟩ := novikov (fun k => (A k)ᶜ) a (by simpa using cov)
  exact ⟨fun k => (B k)ᶜ, fun k => (mb k).compl, fun k => by
    simpa only [compl_compl] using compl_subset_compl.mpr (sub k), hb⟩

variable {P : X → X → Prop}

/-- Saturation of a Borel set is analytic, by projection of a Borel relation. -/
theorem analytic_saturation (m : MeasurableSet {p : X × X | P p.1 p.2})
    {D : Set X} (md : MeasurableSet D) : AnalyticSet {y | ∃ x ∈ D, P x y} := by
  let S : Set (X × X) := {p | p.1 ∈ D ∧ P p.1 p.2}
  have ms : MeasurableSet S := (md.preimage measurable_fst).inter m
  have he : {y | ∃ x ∈ D, P x y} = Prod.snd '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(x,y), ⟨hx, h⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, h⟩, rfl⟩
      exact ⟨x, hx, h⟩
  rw [he]
  exact ms.analyticSet.image_of_continuous continuous_snd

/-- Enlarge one Borel set within an invariant coanalytic set. Each successor
contains the entire saturation of its predecessor. -/
theorem invariant_enlargement (e : Equivalence P)
    (m : MeasurableSet {p : X × X | P p.1 p.2}) {A D : Set X} (a : AnalyticSet Aᶜ)
    (inv : ∀ x y, P x y → x ∈ A → y ∈ A) (md : MeasurableSet D) (sub : D ⊆ A) :
    ∃ B : Set X, MeasurableSet B ∧ D ⊆ B ∧ B ⊆ A ∧ ∀ x y, P x y → x ∈ B → y ∈ B := by
  let Safe := {S : Set X // MeasurableSet S ∧ S ⊆ A}
  have step (S : Safe) : ∃ T : Safe, {y | ∃ x ∈ S.val, P x y} ⊆ T.val := by
    have hin : {y | ∃ x ∈ S.val, P x y} ⊆ A := by
      rintro y ⟨x, hx, h⟩
      exact inv x y h (S.property.2 hx)
    obtain ⟨T, ht, hdis, mt⟩ := (analytic_saturation m S.property.1).measurablySeparable
      a (disjoint_compl_right_iff_subset.mpr hin)
    exact ⟨⟨T, mt, disjoint_compl_left_iff_subset.mp hdis⟩, ht⟩
  choose F hf using step
  let b (n : ℕ) := F^[n] (⟨D, md, sub⟩ : Safe)
  have sat (n : ℕ) : {y | ∃ x ∈ (b n).val, P x y} ⊆ (b (n+1)).val := by
    unfold b
    rw [iterate_succ_apply']
    exact hf _
  refine ⟨⋃ n, (b (n+1)).val, MeasurableSet.iUnion fun n => (b (n+1)).property.1,
    ?_, iUnion_subset fun n => (b (n+1)).property.2, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨0, sat 0 ⟨x, hx, e.refl x⟩⟩
  · intro x y h hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1, sat (n+1) ⟨x, hn, h⟩⟩

/-- The invariant Borel cover refining the given countable invariant coanalytic cover. -/
theorem invariant_cover (e : Equivalence P) (m : MeasurableSet {p : X × X | P p.1 p.2})
    (A : ℕ → Set X) (a : ∀ k, AnalyticSet (A k)ᶜ)
    (inv : ∀ k x y, P x y → x ∈ A k → y ∈ A k) (cov : ∀ x, ∃ k, x ∈ A k) :
    ∃ B : ℕ → Set X, (∀ k, MeasurableSet (B k)) ∧ (∀ k, B k ⊆ A k) ∧
      (∀ k x y, P x y → x ∈ B k → y ∈ B k) ∧ ∀ x, ∃ k, x ∈ B k := by
  obtain ⟨D, md, sub, hd⟩ := borel_refinement A a cov
  choose B mb db ba ib using fun k =>
    invariant_enlargement e m (a k) (inv k) (md k) (sub k)
  refine ⟨B, mb, ba, ib, fun x => ?_⟩
  obtain ⟨k, hx⟩ := hd x
  exact ⟨k, db k hx⟩

end InvariantsUniversality.ThirdOrbit
