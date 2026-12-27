import OrdinaryGraphs1794

/-! The reals and the power of κ in the very extension defined by val.
All comparison maps are members of that extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


structure Sizes (H : FilterOn M P) (κ θ : Cardinal.{u}) (R S : SetObj.{u}) : Prop where
  omega : PresentedOrdinal (segment M ℵ₀) (Trace M N)
  kappa : PresentedOrdinal (segment M κ) (Trace M (Color κ))
  bound : PresentedOrdinal (segment M θ) (Trace M (Color θ))
  power : PresentedOrdinal (segment M (2 ^ κ)) (Trace M (Color (2 ^ κ)))
  naturals : Nonempty (Trace M N ≃ ℕ)
  order : Ordinal.type (α := Trace M N) (· < ·) = (ℵ₀ : Cardinal.{u}).ord
  realSet : R ∈ extension H
  powerSet : S ∈ extension H
  reals : FullSubsets (extension H) (segment M ℵ₀) R
  subsets : FullSubsets (extension H) (segment M κ) S
  continuum : SetBijection (extension H) (segment M κ) R
  cardinal : SetBijection (extension H) (segment M (2 ^ κ)) S
  initial : SetInitial (extension H) (segment M κ)
  minimum : SetInitial (extension H) (segment M (2 ^ κ))
  strict : segment M θ ⊆ segment M κ ∧ ¬SetAtMost (extension H) (segment M κ) (segment M θ)

variable {e : Presentation P B} {H : FilterOn M P} {m : Interpretation G κ θ}
namespace Link
variable (l : Link e H m)
include l

theorem continuum_iff :
    SetBijection (extension H) (segment M κ) (eval e H (Cantor B)) ↔
      SetBijection m.U m.K m.R := by
  simp only [SetBijection,SetFunction,PSet.Mem.congr_right l.same,
    PSet.Mem.congr_right (l.oldOrd m.k),PSet.Mem.congr_right (l.toChart.evaluated m.real)]

theorem initial_iff :
    SetInitial (extension H) (segment M θ) ↔ SetInitial m.U m.T := by
  simp only [SetInitial,SetAtMost,PSet.Mem.congr_right l.same,
    PSet.Mem.congr_right (l.oldOrd m.t)]

theorem sizes (h : m.Realization) :
    Sizes H κ θ (eval e H (Cantor B)) (eval e H (Power.name B κ)) := by
  have o := @PSet.Mem.congr_right _ _ (l.oldOrd m.count)
  have k := @PSet.Mem.congr_right _ _ (l.oldOrd m.k)
  have t := @PSet.Mem.congr_right _ _ (l.oldOrd m.t)
  have q := @PSet.Mem.congr_right _ _ (l.oldOrd m.q)
  have u := @PSet.Mem.congr_right _ _ l.same
  have r := @PSet.Mem.congr_right _ _ (l.toChart.evaluated m.real)
  have p := @PSet.Mem.congr_right _ _ (l.toChart.evaluated m.power)
  refine ⟨?_,?_,?_,?_,h.naturalNumbers,h.orderType,l.toChart.eval_in l.code m.real,
    l.toChart.eval_in l.code m.power,?_,?_,l.continuum_iff.mpr h.continuum,?_,?_,?_,?_⟩
  · simpa only [PresentedOrdinal,o] using h.ordOmega
  · simpa only [PresentedOrdinal,k] using h.ordK
  · simpa only [PresentedOrdinal,t] using h.ordT
  · simpa only [PresentedOrdinal,q] using h.ordQ
  · simpa only [FullSubsets,PSet.subset_iff,o,r,u] using h.reals
  · simpa only [FullSubsets,PSet.subset_iff,k,p,u] using h.subsets
  · simpa only [SetBijection,SetFunction,q,p,u] using h.power
  · simpa only [SetInitial,SetAtMost,k,u] using h.kappa
  · simpa only [SetInitial,SetAtMost,q,u] using h.minimum
  · simpa only [PSet.subset_iff,SetAtMost,t,k,u] using h.strict

end Link
end IU1794.Extension.Internal.Ordinary
end
