import IUHaydonCantor
import IUHaydonIndex

/-! A countable stage retains its projection to the original Cantor law.
A node stores the closed splitting set and graph and the earlier
coordinate maps defined on its unsplit base. -/

open Set MeasureTheory TopologicalSpace
namespace Haydon
noncomputable section

structure Stage where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [haus : T2Space X]
  [base : SecondCountableTopology X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  root : C(X, Cantor.Bits)
  rootLaw : μ.map root = Cantor.law

attribute [instance] Stage.top Stage.compact Stage.haus Stage.base Stage.meas Stage.borel Stage.prob

namespace Stage
variable (s : Stage)

instance inhabitedX : Nonempty s.X := nonempty_of_isProbabilityMeasure s.μ

instance atom : NullSingletonClass s.μ := Cantor.null_singletons
  (Cantor.atomless_of_map s.μ s.root s.root.continuous.measurable s.rootLaw)

theorem radon : s.μ.Regular := by infer_instance

def code : {E : Set s.X // MeasurableSet E} ↪ BorelCode := (exists_borel_coding _).some

def cantor : Stage where
  X := Cantor.Bits
  μ := Cantor.law
  root := ContinuousMap.id _
  rootLaw := Measure.map_id

end Stage

abbrev Branch := ∀ (s : Stage) (F : Set s.X), {φ : s.X → Bool // ContinuousOn φ Fᶜ}

def zeroBranch : Branch := fun _ _ => ⟨fun _ => false, continuousOn_const⟩

structure Node where
  s : Stage
  F : Set s.X
  closed : IsClosed F
  thin : IsNowhereDense F
  large : 3 / 4 ≤ s.μ F
  φ : s.X → Bool
  cont : ContinuousOn φ Fᶜ
  read : ∀ (_ : Index) (T : Stage), C(s.X, T.X)

namespace Node
variable (n : Node)

def out : Stage where
  X := Split.Space n.F n.φ
  compact := Split.compactSpace n.closed n.cont
  μ := Split.law n.s.μ n.F n.φ
  prob := Split.probability n.s.μ n.closed n.cont
  root := n.s.root.comp ⟨Split.proj, Split.continuous_proj⟩
  rootLaw := by
    change Measure.map (n.s.root ∘ Split.proj) (Split.law n.s.μ n.F n.φ) = _
    rw [← Measure.map_map n.s.root.continuous.measurable Split.continuous_proj.measurable,
      Split.map_proj n.s.μ n.closed n.cont, n.s.rootLaw]

def forget : C(n.out.X,n.s.X) := ⟨Split.proj, Split.continuous_proj⟩

theorem forget_onto : Function.Surjective n.forget := Split.surjective_proj

theorem forget_map : n.out.μ.map n.forget = n.s.μ :=
  Split.map_proj n.s.μ n.closed n.cont

def bit : C(n.out.X,Bool) := ⟨fun x => x.val.2, continuous_snd.comp continuous_subtype_val⟩

theorem point_ext (x y : n.out.X) (h : n.forget x = n.forget y) (e : n.bit x = n.bit y) :
    x = y := Subtype.ext (Prod.ext h e)

theorem bit_off (x : n.out.X) (h : n.forget x ∉ n.F) : n.bit x = n.φ (n.forget x) :=
  x.property.resolve_left h

end Node

#print axioms Stage.atom
#print axioms Node.out
#print axioms Node.forget_map
#print axioms Node.point_ext
end
end Haydon
