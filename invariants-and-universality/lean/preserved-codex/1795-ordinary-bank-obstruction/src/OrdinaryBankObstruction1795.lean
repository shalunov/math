import PrimeRowSums1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {P : Type u} [Preorder P] {e : Presentation P B} {flag : Bool}

def CoresBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M P g) κ →
        WeightResult M (U M P g) κ θ ∧ SharedAxes M (U M P g) κ θ ∧
        WithObstruction M (U M P g) κ θ ∧ PrimeSpaces (U M P g) (segment M ℵ₀))

theorem coresBySets (r : BanksBySets e κ θ flag) : CoresBySets e κ θ flag := by
  have p := obstructionBySets r
  unfold ObstructionBySets at p
  unfold CoresBySets
  filter_upwards [p] with M h
  refine ⟨h.1,fun g hg => ?_⟩
  obtain ⟨b,f,s⟩ := h.2 g hg
  refine ⟨b,f,fun guard => ?_⟩
  obtain ⟨wr,a,t⟩ := s guard
  obtain ⟨B,hb,G,m,c⟩ := wr.prior.prior.donor.frame
  obtain ⟨_,_,_,_,code,_⟩ := wr.ordinary
  exact ⟨wr,a,t,primeSpaces c code.omega (ordinalDown wr.prior.prior.donor.minimum.omega)⟩

open scoped Ordinal

/-- Simultaneous table bank, finite prime supports and the row obstruction
to any supplied embedding. This does not construct the completed guests. -/
theorem ordinary_bank_obstruction_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        CoresBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ CoresBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ CoresBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_table_bank_17_9_5.{u}
  constructor
  · intro hg
    obtain ⟨a,w⟩ := jump hg
    exact ⟨a,coresBySets w⟩
  intro κ hk hs hc
  obtain ⟨b,a,w⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,a,coresBySets w⟩
  obtain ⟨u,z⟩ := b B h
  exact ⟨u,coresBySets z⟩

end IU1795.Ordinary.Transport
end
