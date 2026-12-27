import GuestTransfer1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

variable {s : Scene M B} {a b c i j k z f X e m r o D Z K T : S.{u}}
  {d g : Weight.Raw.{u}}
set_option maxHeartbeats 1600000

variable {flag : Bool} {P : Type u} [Preorder P] {e₀ : Presentation P B}

/-- Enrich the local proof context with derived facts. The value on
the full name domain is definitionally unchanged. -/
def withSelection (κ : Cardinal.{u}) (A : Fml B) : Fml B where
  val := A.val
  run {M} s n x := Frame s.V s.m → Selects s ((tagging B κ).test s) →
    Own M (ord B (2 ^ κ)) → A.run s n x
  sound n ρ := by
    filter_upwards [A.sound n ρ,closedOps (B := B),collecting (tagging B κ),
      own (ord B (2 ^ κ))] with _ u y t q s x r
    exact (u s x r).trans ⟨fun h _ _ _ => h,fun h => h ⟨s.same,y⟩ (t s) q⟩

/-- No fragment, interpretation or generic-filter argument occurs in
the evaluation of this Boolean sentence. -/
def statement (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) (cohen : Bool) : B :=
  (Fml.printed cohen (.initial κ) (.initial θ) (.initial (2 ^ κ))).full

def continuumTest (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : B :=
  (Fml.powers (.initial ℵ₀) (.initial κ)).full

theorem fullGuest (d : Covers e₀)
    (v : ∀ᶠ M in club, ∀ H : FilterOn M P, Evaluation e₀ H κ θ)
    (w : GuestBySets e₀ κ θ flag) : Guard B κ flag ≤ statement B κ θ flag := by
  apply reflect_full d v w (withSelection κ (Fml.printed flag
    (.initial κ) (.initial θ) (.initial (2 ^ κ))))
  intro M s h e c t j
  exact (Runs.printed flag (Read.initial κ) (Read.initial θ) (Read.initial (2 ^ κ)) :
    Runs s 0 (fun _ => segment M ℵ₀) _ _).mpr (readPrinted c t j h e)

theorem fullContinuum (d : Covers e₀)
    (v : ∀ᶠ M in club, ∀ H : FilterOn M P, Evaluation e₀ H κ θ)
    (w : GuestBySets e₀ κ θ flag) : Guard B κ flag ≤ continuumTest B κ := by
  apply reflect_full d v w (Fml.powers (.initial ℵ₀) (.initial κ))
  intro M s h _
  exact (Runs.powers (Read.initial ℵ₀) (Read.initial κ) :
    Runs s 0 (fun _ => segment M ℵ₀) _ _).mpr (readPowers h.2.1)

end IU1795.Forcing
end
