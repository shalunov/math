import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-! A common countable family of ranks for a Borel family of well-founded relations.
The parameter space can have arbitrary universe. Only the vertices and finite
prefixes enter the relation whose rank is taken. -/

namespace InvariantsUniversality.HomogeneousHost

open Set MeasureTheory

namespace UniformRank

variable {A : Type}

abbrev Node (A : Type) := A × (Σ n : ℕ, Fin n → ℕ)

def reads (x : Node A) (p : ℕ → ℕ) : Prop :=
  ∀ i (h : i < x.2.1), p i = x.2.2 ⟨i,h⟩

/-- Every continuation of the child's prefix must witness this edge. -/
def edge (C : (ℕ → ℕ) → A → A → Bool) (x y : Node A) : Prop :=
  y.2.1 < x.2.1 ∧
  (∀ p, reads x p → reads y p) ∧
  (∀ p, reads x p → C p x.1 y.1 = true)

theorem edge_wf (C : (ℕ → ℕ) → A → A → Bool)
    (wf : ∀ p, WellFounded (fun a b => C p a b = true)) :
    WellFounded (edge C) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  have grows (n : ℕ) : n ≤ (f n).2.1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf n).1)
  have inherits (p : ℕ → ℕ) (n m : ℕ) (hnm : n ≤ m) : reads (f m) p → reads (f n) p := by
    induction m, hnm using Nat.le_induction with
    | base => exact id
    | succ m _ ih => exact fun h => ih ((hf m).2.1 p h)
  let p (i : ℕ) := (f (i+1)).2.2 ⟨i,grows (i+1)⟩
  have allRead (n : ℕ) : reads (f n) p := by
    intro i hi
    let m := max n (i+1)
    let q (j : ℕ) := if h : j < (f m).2.1 then (f m).2.2 ⟨j,h⟩ else 0
    have hq : reads (f m) q := fun j hj => by simp [q,hj]
    exact ((inherits q (i+1) m (le_max_right ..) hq) i (grows (i+1))).symm.trans
      ((inherits q n m (le_max_left ..) hq) i hi)
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wf p)).false
    ⟨fun n => (f n).1, fun n => (hf n).2.2 p (allRead (n+1))⟩

theorem stable (C : (ℕ → ℕ) → A → A → Bool) (cont : Continuous C)
    (p : ℕ → ℕ) {a b : A} (hab : C p a b = true) :
    ∃ m, ∀ q : ℕ → ℕ, (∀ i < m, q i = p i) → C q a b = true := by
  have hc : Continuous (fun q => C q a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp cont)
  have hU : IsOpen {q | C q a b = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage hc
  obtain ⟨s, ⟨q,m,rfl⟩, hp, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show p ∈ {q | C q a b = true} from hab) hU
  rw [← PiNat.mem_cylinder_iff_eq.mp hp] at sub
  exact ⟨m, fun _ h => sub h⟩

end UniformRank

open UniformRank

/-- For each parameter, take at each vertex the least rank available along its
prefixes. To compare with the parent's minimum, extend the child's prefix
far enough for continuity to settle this particular edge. -/
theorem countable_uniform_rank {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {A : Type} [Countable A] (R : Y → A → A → Prop)
    (m : ∀ a b, MeasurableSet {y | R y a b}) (wf : ∀ y, WellFounded (R y))
    (depth : A → ℕ) (step : ∀ y a b, R y a b → depth a = depth b + 1) :
    ∃ κ : Set Ordinal.{0}, κ.Countable ∧ ∀ y, ∃ r : A → κ,
      ∀ a b, R y a b → r a < r b := by
  classical
  let F : Y → A → A → Bool := fun y a b => if R y a b then true else false
  have fm : Measurable F := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => Measurable.ite (m a b) measurable_const measurable_const
  have ha : AnalyticSet (range F) := by
    simpa only [image_univ] using MeasurableSet.univ.analyticSet_image fm
  rw [AnalyticSet] at ha
  rcases ha with empty | ⟨C,cont,ran⟩
  · refine ⟨∅,countable_empty,fun y => ?_⟩
    exact (show F y ∈ (∅ : Set (A → A → Bool)) by rw [← empty]; exact mem_range_self y).elim
  have cwf (p : ℕ → ℕ) : WellFounded (fun a b => C p a b = true) := by
    obtain ⟨y,hy⟩ : C p ∈ range F := ran ▸ mem_range_self p
    rw [← hy]
    exact (wf y).mono fun a b h => by simpa [F] using h
  let : WellFounded (edge C) := edge_wf C cwf
  let rank := WellFounded.rank (edge C)
  refine ⟨range rank, countable_range rank, fun y => ?_⟩
  obtain ⟨p,hp⟩ : F y ∈ range C := by rw [ran]; exact mem_range_self y
  let stage (a : A) (n : ℕ) : Node A := (a,⟨depth a + n,fun i => p i.val⟩)
  let idx (a : A) := Function.argmin (fun n => rank (stage a n))
  refine ⟨fun a => ⟨rank (stage a (idx a)),mem_range_self _⟩, fun a b hab => ?_⟩
  have cp : C p a b = true := by rw [hp]; simp [F,hab]
  obtain ⟨k,hk⟩ := stable C cont p cp
  let n := idx b + k
  have he : edge C (stage a n) (stage b (idx b)) := by
    have lt : depth b + idx b < depth a + n := by
      rw [step y a b hab]
      unfold n
      omega
    refine ⟨lt, fun q hq i hi => hq i (lt_trans hi lt), fun q hq => hk q ?_⟩
    intro i hi
    have h : i < depth a + n := by unfold n; omega
    exact hq i h
  change rank (stage a (idx a)) < rank (stage b (idx b))
  exact lt_of_le_of_lt (Function.argmin_le (fun j => rank (stage a j)) n)
    (WellFounded.rank_lt_of_rel he)

#print axioms countable_uniform_rank

end InvariantsUniversality.HomogeneousHost
