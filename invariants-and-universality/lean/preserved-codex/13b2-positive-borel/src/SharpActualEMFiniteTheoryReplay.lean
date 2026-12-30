import SharpActualEMUniqueTypeExtension
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- A finite external formula probe transported across actual uniquely
decoded witnesses. Each continuation is built on the environment formed
by the preceding register values, not independent choices of each
parameter. The tape describes ordinary finite syntax only. -/
inductive SharpEMFiniteTheoryReplay {X : Type}
    (r : X → X → Prop) (C T : X → Prop) :
    (Nat → X) → (Nat → X) → (Nat → X) → (Nat → X) → Prop where
  | done (s t : Nat → X) : SharpEMFiniteTheoryReplay r C T s t s t
  | step {s t s' t' : Nat → X} (selector : Formula) (x y : X)
      (xc : C x) (yt : T y)
      (sx : sharpClassSat r C (push x s) selector)
      (sy : sharpClassSat r T (push y t) selector)
      (ux : ∀ z, C z → sharpClassSat r C (push z s) selector → z = x)
      (uy : ∀ z, T z → sharpClassSat r T (push z t) selector → z = y)
      (rest : SharpEMFiniteTheoryReplay r C T (push x s) (push y t) s' t') :
      SharpEMFiniteTheoryReplay r C T s t s' t'

/-- The same tuple of finite register reads carries all ordinary formulas,
rather than just the atomic equality and membership tests. -/
theorem sharp_actual_em_finite_theory_replay {X : Type}
    {r : X → X → Prop} {C T : X → Prop} {s t s' t' : Nat → X}
    (h : SharpEMFiniteTheoryReplay r C T s t s' t')
    (base : ∀ f : Formula, sharpClassSat r C s f ↔ sharpClassSat r T t f) :
    ∀ f : Formula, sharpClassSat r C s' f ↔ sharpClassSat r T t' f := by
  induction h with
  | done => exact base
  | @step a b a' b' q x y xc yt sx sy ux uy rest ih =>
    exact ih (sharp_actual_em_unique_type_extend r C T a b q x y base xc yt sx sy ux uy)

end IU13B2.Dyadic.InternalTree.Loom
