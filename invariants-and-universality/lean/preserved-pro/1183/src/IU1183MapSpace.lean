module
public import IU1183Choice
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Defs
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter
variable {X J : Type*} [MeasurableSpace X]

def labelSetoid (μ : Measure X) (J : Type*) : Setoid (LabelFn X J) where
  r f g := f.val =ᵐ[μ] g.val
  iseqv := ⟨fun _ => .rfl,fun h => h.symm,fun h k => h.trans k⟩

/-- Measurable maps of separable range into a discrete label space, modulo
equality almost everywhere. A separable discrete range is countable. -/
def MapSpace (μ : Measure X) (J : Type*) := Quotient (labelSetoid μ J)

def mkLabel (μ : Measure X) (f : LabelFn X J) : MapSpace μ J :=
  Quotient.mk (labelSetoid μ J) f

theorem mkLabel_surj (μ : Measure X) (J : Type*) : Surjective (mkLabel (J := J) μ) := by
  intro a
  exact Quotient.exists_rep a

def labelDist (μ : Measure X) (x y : MapSpace μ J) : ℝ :=
  Quotient.liftOn₂' (s₁ := labelSetoid μ J) (s₂ := labelSetoid μ J) x y
    (fun f g => μ.real {t | f.val t ≠ g.val t}) (by
      intro f g h k hf hg
      apply measureReal_congr
      change f.val =ᵐ[μ] h.val at hf
      change g.val =ᵐ[μ] k.val at hg
      filter_upwards [hf,hg] with t ht kt
      rw [ht,kt])

instance (μ : Measure X) [IsFiniteMeasure μ] (J : Type*) : MetricSpace (MapSpace μ J) where
  dist := labelDist μ
  dist_self x := by
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J x
    change μ.real {t | f.val t ≠ f.val t} = 0
    simp
  dist_comm x y := by
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J x
    obtain ⟨g,rfl⟩ := mkLabel_surj μ J y
    change μ.real {t | f.val t ≠ g.val t} = μ.real {t | g.val t ≠ f.val t}
    exact congrArg μ.real (Set.ext fun _ => ne_comm)
  dist_triangle x y z := by
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J x
    obtain ⟨g,rfl⟩ := mkLabel_surj μ J y
    obtain ⟨h,rfl⟩ := mkLabel_surj μ J z
    change μ.real {t | f.val t ≠ h.val t} ≤
      μ.real {t | f.val t ≠ g.val t} + μ.real {t | g.val t ≠ h.val t}
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro t ht
    by_cases he : f.val t = g.val t
    · exact Or.inr fun h' => ht (he.trans h')
    · exact Or.inl he
  eq_of_dist_eq_zero := by
    intro x y h
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J x
    obtain ⟨g,rfl⟩ := mkLabel_surj μ J y
    change μ.real {t | f.val t ≠ g.val t} = 0 at h
    apply Quotient.sound
    change f.val =ᵐ[μ] g.val
    exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)

theorem dist_mkLabel (μ : Measure X) [IsFiniteMeasure μ] (f g : LabelFn X J) :
    dist (mkLabel μ f) (mkLabel μ g) = μ.real {x | f.val x ≠ g.val x} := rfl

#print axioms mkLabel_surj
#print axioms dist_mkLabel
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
