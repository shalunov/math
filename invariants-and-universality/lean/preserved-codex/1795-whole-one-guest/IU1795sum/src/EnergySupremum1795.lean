import EnergyWitness1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}

open IU179.Packing
variable {p : S.{u}} {q : ℝ} (D₁ : Coordinates R₁ ops U)

theorem upperBound (hv : v ∈ U) (hp : p ∈ X) (hq : 2 < q) (eq : L.val p = q/2)
    (r : ℝ) (u : ∀ t ∈ X, Price R₁ ops v p t → L.val t ≤ r) :
    Linear.length R₁ q (D₁.val v) ^ q ≤ r := by
  classical
  apply IU179.Packing.length_pow_le _ _ _ _ hq
  intro s adm
  let f := s.filter Finset.Nonempty
  have small := Finset.filter_subset Finset.Nonempty s
  have leg : Admissible (allowed R₁) f := ⟨fun _ h => adm.1 _ (small h),
    fun _ h _ k => adm.2 (small h) (small k)⟩
  obtain ⟨t,ht,w,h⟩ := writeEnergy D₁ hv hp hq eq f leg (fun _ z => (Finset.mem_filter.mp z).2)
  refine le_trans (le_of_eq ?_) (u _ ht w)
  rw [h,energy,energy]
  symm
  apply Finset.sum_subset small
  intro i hi z
  have e := Finset.not_nonempty_iff_eq_empty.mp (fun l => z (Finset.mem_filter.mpr ⟨hi,l⟩))
  rw [e,Finset.sum_empty,Real.zero_rpow (by linarith)]

theorem normBelow (hv : v ∈ U) (hp : p ∈ X) (hq : 2 < q) (eq : L.val p = q/2)
    (r : ℝ) (hr : 0 ≤ r) :
    r < Linear.length R₁ q (D₁.val v) ↔ ∃ t ∈ X, Price R₁ ops v p t ∧ r ^ q < L.val t := by
  have pos : 0 ≤ Linear.length R₁ q (D₁.val v) :=
    IU179.Packing.length_nonneg _ _ _ _ hq _
  rw [← Real.rpow_lt_rpow_iff hr pos (by linarith : 0 < q)]
  constructor
  · intro h
    by_contra! z
    exact h.not_ge (upperBound D₁ hv hp hq eq _ z)
  rintro ⟨t,_,w,h⟩
  exact h.trans_le (energyRead D₁ hv hq eq w)

end IU1795.Ordinary.Total
end
