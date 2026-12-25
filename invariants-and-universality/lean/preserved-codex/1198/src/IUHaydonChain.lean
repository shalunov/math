import IUHaydonStage
import IUHaydonRadon

/-! The tower keeps the output of each split. The base is the inverse
limit of earlier outputs, or the fair Cantor space initially.
When the earlier indices have a maximum this limit is canonically the
last output. -/

open Set MeasureTheory TopologicalSpace
namespace Haydon
noncomputable section

def link (i : Index) (u v : Node) : C(v.out.X,u.out.X) :=
  (v.read i u.out).comp v.forget

variable {A : Type} [LinearOrder A] (t : A → Index) (V : A → Node)

def bond (i j : A) (_ : i ≤ j) : C((V j).out.X, (V i).out.X) :=
  if e : i = j then e ▸ ContinuousMap.id (V i).out.X else link (t i) (V i) (V j)

theorem bond_self (i : A) (x : (V i).out.X) : bond t V i i le_rfl x = x := by
  simp [bond]

theorem bond_lt {i j : A} (h : i < j) : bond t V i j h.le = link (t i) (V i) (V j) :=
  by simp [bond, h.ne]

structure Coherent : Prop where
  onto : ∀ i j, i < j → Function.Surjective (link (t i) (V i) (V j))
  push : ∀ i j, i < j → (V j).out.μ.map (link (t i) (V i) (V j)) = (V i).out.μ
  comp : ∀ i j k, i < j → j < k → ∀ x,
    link (t i) (V i) (V j) (link (t j) (V j) (V k) x) = link (t i) (V i) (V k) x

namespace Coherent
variable {t V} (hV : Coherent t V)
include hV

theorem surj (i j : A) (h : i ≤ j) : Function.Surjective (bond t V i j h) := by
  rcases h.eq_or_lt with rfl | hlt
  · exact fun x => ⟨x, bond_self t V _ _⟩
  rw [bond_lt t V hlt]
  exact hV.onto i j hlt

theorem map (i j : A) (h : i ≤ j) : (V j).out.μ.map (bond t V i j h) = (V i).out.μ := by
  rcases h.eq_or_lt with rfl | hlt
  · change (V i).out.μ.map (bond t V i i le_rfl) = _
    rw [show ⇑(bond t V i i le_rfl) = id from funext (bond_self t V i), Measure.map_id]
  rw [bond_lt t V hlt]
  exact hV.push i j hlt

theorem trans (i j k : A) (h : i ≤ j) (g : j ≤ k) (x : (V k).out.X) :
    bond t V i j h (bond t V j k g x) = bond t V i k (h.trans g) x := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [bond_self]
  rcases g.eq_or_lt with rfl | glt
  · rw [bond_self]
  rw [bond_lt t V hlt, bond_lt t V glt, bond_lt t V (hlt.trans glt)]
  exact hV.comp i j k hlt glt x

variable [Nonempty A]
local instance limitMeas : MeasurableSpace (Limit (bond t V)) := borel _
local instance limitBorel : BorelSpace (Limit (bond t V)) := ⟨rfl⟩

theorem law :
    ∃! ν : Measure (Limit (bond t V)), IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ i, ν.map (proj (bond t V) i) = (V i).out.μ := by
  exact limit_law (bond t V) (fun i => (V i).out.μ)
    (bond_self t V) hV.trans hV.surj hV.map
end Coherent

#print axioms Coherent.law
end
end Haydon
