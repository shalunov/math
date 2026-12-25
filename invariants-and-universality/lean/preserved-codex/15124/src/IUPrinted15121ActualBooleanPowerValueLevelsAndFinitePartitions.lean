import IUPrinted15121ActualBooleanPowerFunctorialEmbeddingAndFiniteHostLift
import Mathlib.Data.Finset.Lattice.Fold

open Set TopologicalSpace

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

namespace StonePoint

variable {B : Type u} [BooleanAlgebra B]

theorem mem_ext_of_all_actual_points {b c : B} (h : ∀ p : StonePoint B, p.mem b ↔ p.mem c) :
    b = c :=
  canonicalClopen_bijective.1 (Clopens.ext (Set.ext h))

theorem mem_finset_sup_iff {D : Type w} (p : StonePoint B) (s : Finset D) (f : D → B) :
    p.mem (s.sup f) ↔ ∃ i ∈ s, p.mem (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, p.bot_notMem, Finset.notMem_empty, false_and, exists_false]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, p.sup_mem, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨j,hj,h⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr hj,h⟩
    · rintro ⟨j,(rfl | hj),h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,h⟩

theorem mem_finset_inf_iff {D : Type w} (p : StonePoint B) (s : Finset D) (f : D → B) :
    p.mem (s.inf f) ↔ ∀ i ∈ s, p.mem (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, p.top_mem, Finset.notMem_empty, false_implies, implies_true]
  | @insert i s hi ih =>
    rw [Finset.inf_insert, p.inf_mem, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨h,hs⟩ j (rfl | hj)
      · exact h
      · exact hs j hj
    · intro h
      exact ⟨h i (Or.inl rfl),fun j hj => h j (Or.inr hj)⟩

end StonePoint

namespace BooleanPower

variable {B A : Type u} [BooleanAlgebra B]

/-- The exact Boolean element representing the actual value fibre.
This is not an externally supplied partition. -/
abbrev actualLevel (f : BooleanPower B A) (a : A) : B :=
  clopenFiberCode f a

theorem actualLevel_read (f : BooleanPower B A) (a : A) (p : StonePoint B) :
    p.mem (actualLevel f a) ↔ f p = a := by
  change p ∈ ((StonePoint.canonicalClopenOrderIso (B := B)) (actualLevel f a) :
    Clopens (StonePoint B)) ↔ _
  rw [actualLevel, clopenFiberCode, OrderIso.apply_symm_apply]
  rfl

theorem actualLevel_ext {f g : BooleanPower B A}
    (h : ∀ a, actualLevel f a = actualLevel g a) : f = g :=
  clopenFiberCode_injective (funext h)

variable [Fintype A]

def ActualFiniteLevels (z : A → B) : Prop :=
  (∀ a b, a ≠ b → z a ⊓ z b = ⊥) ∧ Finset.univ.sup z = ⊤

theorem actualLevel_finite_partition (f : BooleanPower B A) :
    ActualFiniteLevels (actualLevel f) := by
  refine ⟨fun a b hab => StonePoint.mem_ext_of_all_actual_points (fun p => ?_),
    StonePoint.mem_ext_of_all_actual_points (fun p => ?_)⟩
  · rw [p.inf_mem, actualLevel_read, actualLevel_read]
    exact ⟨fun ⟨h,h'⟩ => (hab (h.symm.trans h')).elim,fun h => (p.bot_notMem h).elim⟩
  · rw [StonePoint.mem_finset_sup_iff]
    exact ⟨fun _ => p.top_mem,fun _ => ⟨f p,Finset.mem_univ _,(actualLevel_read f (f p) p).2 rfl⟩⟩

theorem ActualFiniteLevels.existsUnique_at_point {z : A → B} (hz : ActualFiniteLevels z)
    (p : StonePoint B) : ∃! a, p.mem (z a) := by
  have ht : p.mem (Finset.univ.sup z) := by rw [hz.2]; exact p.top_mem
  obtain ⟨a,_,ha⟩ := (StonePoint.mem_finset_sup_iff _ _ _).1 ht
  refine ⟨a,ha,fun b hb => ?_⟩
  by_contra hn
  have hh := (p.inf_mem (z b) (z a)).2 ⟨hb,ha⟩
  rw [hz.1 b a hn] at hh
  exact p.bot_notMem hh

/-- The inverse from true finite partitions to the same native
locally constant maps on the same Stone space. -/
def actualPowerOfFiniteLevels (z : A → B) (hz : ActualFiniteLevels z) : BooleanPower B A := by
  classical
  let f (p : StonePoint B) : A := (hz.existsUnique_at_point p).choose
  have read (p : StonePoint B) (a : A) : f p = a ↔ p.mem (z a) :=
    ⟨fun he => he ▸ (hz.existsUnique_at_point p).choose_spec.1,
      fun ha => ((hz.existsUnique_at_point p).choose_spec.2 a ha).symm⟩
  refine ⟨f, IsLocallyConstant.iff_isOpen_fiber.2 (fun a => ?_)⟩
  have hEq : (f ⁻¹' {a}) = StonePoint.basic (z a) := by
    ext p
    exact (Set.mem_singleton_iff).trans (read p a)
  rw [hEq]
  exact StonePoint.basic_open _

theorem actualPowerOfFiniteLevels_level (z : A → B) (hz : ActualFiniteLevels z) (a : A) :
    actualLevel (actualPowerOfFiniteLevels z hz) a = z a := by
  apply StonePoint.mem_ext_of_all_actual_points
  intro p
  rw [actualLevel_read]
  change (hz.existsUnique_at_point p).choose = a ↔ p.mem (z a)
  exact ⟨fun he => he ▸ (hz.existsUnique_at_point p).choose_spec.1,
    fun ha => ((hz.existsUnique_at_point p).choose_spec.2 a ha).symm⟩

def actualLevelOperationAddresses {σ : Signature.{v}} [AlgebraOf σ A] (o : σ.Op) (a : A) :
    Finset (Fin (σ.arity o) → A) := by
  classical
  exact Finset.univ.filter (fun t => AlgebraOf.eval o t = a)

/-- All original operations act on levels by the literal finite table
of values of that same operation of A. Includes nullary symbols. -/
theorem actualLevel_eval {σ : Signature.{v}} [AlgebraOf σ A] (o : σ.Op)
    (f : Fin (σ.arity o) → BooleanPower B A) (a : A) :
    actualLevel (AlgebraOf.eval o f) a =
      (actualLevelOperationAddresses o a).sup
        (fun t => Finset.univ.inf (fun i => actualLevel (f i) (t i))) := by
  classical
  apply StonePoint.mem_ext_of_all_actual_points
  intro p
  rw [actualLevel_read,eval_apply, StonePoint.mem_finset_sup_iff]
  simp only [actualLevelOperationAddresses, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i => f i p,h,?_⟩
    exact (StonePoint.mem_finset_inf_iff _ _ _).2
      (fun i _ => (actualLevel_read (f i) (f i p) p).2 rfl)
  · rintro ⟨t,ht,hm⟩
    have he : (fun i => f i p) = t := funext (fun i =>
      (actualLevel_read (f i) (t i) p).1
        ((StonePoint.mem_finset_inf_iff _ _ _).1 hm i (Finset.mem_univ _)))
    rw [he]
    exact ht

end BooleanPower
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualLevel_finite_partition
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualPowerOfFiniteLevels_level
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualLevel_eval
