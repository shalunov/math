import CountPaths

/-! §3.3.2. Borel tests on lists of representatives. Only equality of the
represented vertices and their edge relation need Borel comparison tests. -/
namespace InvariantsUniversality.CountArity
open Set Function
open scoped Classical
universe u v
variable {A : Type u} {B : Type v} {R : A → A → Prop} {ρ : B → A} {T : Set B}

theorem listed_countable (ρ : B → A) (T : Set B) (b : ℕ → B) :
    (listed ρ T b).Countable := by
  apply (countable_range (ρ ∘ b)).mono
  rintro _ ⟨i,_,rfl⟩
  exact mem_range_self i

theorem listed_reindex (ρ : B → A) (T : Set B) (b : ℕ → B) {σ : ℕ → ℕ}
    (h : Surjective σ) : listed ρ T (b ∘ σ) = listed ρ T b := by
  ext x
  constructor
  · rintro ⟨i,hi,eq⟩
    exact ⟨σ i,hi,eq⟩
  · rintro ⟨i,hi,eq⟩
    obtain ⟨j,rfl⟩ := h i
    exact ⟨j,hi,eq⟩

variable [MeasurableSpace B]
  (eq : MeasurableSet {p : B × B | ρ p.1 = ρ p.2})
  (ed : MeasurableSet {p : B × B | R (ρ p.1) (ρ p.2)})
  (mt : MeasurableSet T)

include eq in
private theorem equal_at (i j : ℕ) :
    MeasurableSet {b : ℕ → B | ρ (b i) = ρ (b j)} :=
  eq.preimage (f := fun b : ℕ → B => (b i,b j)) ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

include mt eq in
theorem listed_infinite : MeasurableSet {b : ℕ → B | (listed ρ T b).Infinite} := by
  have e : {b : ℕ → B | (listed ρ T b).Finite} =
      ⋃ n : ℕ, ⋂ i : ℕ, {b : ℕ → B | b i ∈ T → ∃ j : Fin (n+1), ρ (b j) = ρ (b i)} := by
    ext b
    constructor
    · intro h
      let _ : Finite (listed ρ T b) := (show (listed ρ T b).Finite from h).to_subtype
      have pick (x : listed ρ T b) : ∃ j, b j ∈ T ∧ ρ (b j) = x.val := x.property
      choose f _ hf using pick
      obtain ⟨n,hn⟩ := (finite_range f).bddAbove
      refine mem_iUnion.mpr ⟨n,mem_iInter.mpr fun i hi => ?_⟩
      let x : listed ρ T b := ⟨ρ (b i), i,hi,rfl⟩
      exact ⟨⟨f x,Nat.lt_succ_of_le (hn (mem_range_self x))⟩,hf x⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      apply (finite_range (fun j : Fin (n+1) => ρ (b j))).subset
      rintro _ ⟨i,hi,rfl⟩
      exact mem_iInter.mp hn i hi
  change MeasurableSet {b : ℕ → B | (listed ρ T b).Finite}ᶜ
  rw [e]
  apply MeasurableSet.compl
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i => ?_
  apply MeasurableSet.imp (mt.preimage (measurable_pi_apply i))
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun j => equal_at eq j.val i

private theorem mAnd {p q : (ℕ → B) → Prop}
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

include eq ed mt

theorem walk_borel (i j n : ℕ) :
    MeasurableSet {b : ℕ → B | walk R ρ T b i n (ρ (b j))} := by
  induction n generalizing j with
  | zero => exact equal_at eq i j
  | succ n ih =>
    simp only [walk_succ, ofPred_exists]
    exact MeasurableSet.iUnion fun l => (mt.preimage (measurable_pi_apply l)).inter
      ((ih l).inter (ed.preimage (f := fun b : ℕ → B => (b l,b j)) ((measurable_pi_apply l).prodMk (measurable_pi_apply j))))

theorem reached_borel (i j : ℕ) :
    MeasurableSet {b : ℕ → B | reached R ρ T b i j} := by
  apply mAnd (p := fun b => b j ∈ T) (mt.preimage (measurable_pi_apply j))
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun n => walk_borel eq ed mt i j n

theorem rooted_borel (i k : ℕ) :
    MeasurableSet {b : ℕ → B | rooted R ρ T b i k} := by
  apply mAnd (p := fun b => b i ∈ T) (mt.preimage (measurable_pi_apply i))
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro u
  apply mAnd
  · rw [ofPred_forall]
    exact MeasurableSet.iInter fun a => reached_borel eq ed mt i (u a)
  apply mAnd
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
      (equal_at eq (u a) (u c)).imp (MeasurableSet.const (a = c))
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply (reached_borel eq ed mt i j).imp
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun a => equal_at eq (u a) j

theorem size_borel (k : ℕ) :
    MeasurableSet {b : ℕ → B | HasSize R (listed ρ T b) k} := by
  simp only [size_iff_rooted, ofPred_exists]
  exact MeasurableSet.iUnion fun i => rooted_borel eq ed mt i k

theorem color_borel : Measurable (fun b : ℕ → B => color R (listed ρ T b)) := by
  apply Measurable.of_eval
  intro n
  have h : Measurable (fun b : ℕ → B =>
      if HasSize R (listed ρ T b) (2*n+3) then true else false) :=
    Measurable.ite (size_borel eq ed mt (2*n+3)) measurable_const measurable_const
  simpa [color, Bool.ite_true_left] using h

end InvariantsUniversality.CountArity
