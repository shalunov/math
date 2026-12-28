import IU1712SamePower
/-! Exact continued and stopped products. The code production is conditional on ground presentations of the operations of the Boolean books. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

/-- Both receivers bind one M and the literal product orders. No identification
of any scheduled external label with an internal successor is supplied. -/
def PairReceivers {r : Cardinal.{u}} (A : GroundScale r 0) (d₀ d₁ : ∀ i, Factor (A.ν i)) : Prop :=
  ∀ (M : ZFSet.{u}) (h₀ : Contains (ProductOrder d₀) M)
    (h₁ : Contains (ProductOrder d₁) M) (b : GroundZF M),
    OrdinalChoice M → ord r.ord ∈ M →
    ∀ (G₀ : Set (stage h₀).forcing.Conditions) (G₁ : Set (stage h₁).forcing.Conditions)
      (g₀ : Generic (stage h₀).forcing G₀) (g₁ : Generic (stage h₁).forcing G₁),
      omega ∈ extension (stage h₀).forcing G₀ → omega ∈ extension (stage h₁).forcing G₁ →
      ∀ l : Levels r,
      ((∀ m, OneBook (stage h₀) l m) → Continued b g₀ l) ∧
      (OneBook (stage h₁) l .ordinary → OneBook (stage h₁) l .forest →
        LastBook (stage h₁) l → Arithmetic (extension (stage h₁).forcing G₁) r → Stopped b g₁ l)

theorem receivers {A : GroundScale r 0} {d₀ d₁ : ∀ i, Factor (A.ν i)}
    (hr : 1 < r) (a : Side (ProductOrder d₀) r 1) (z : Side (ProductOrder d₁) r (succ r)) :
    PairReceivers A d₀ d₁ := by
  intro M h₀ h₁ b ac hl G₀ G₁ g₀ g₁ ho₀ ho₁ l
  exact ⟨continued b ac g₀ a hr ho₀ hl,
    fun o f t ar => stopped b ac g₁ z hr ho₁ hl ar o f t⟩

theorem matched_producers
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hr : r.IsSingular) (α : Ordinal.{u}) (e : ℵ_ α = r) (small : α.card + ℵ₀ < r) :
    ∃ A : GroundScale r 0, ∃ d₀ d₁ : ∀ i, Factor (A.ν i),
      OnSites A ∅ gch d₀ ∧ OnSites A Set.univ gch d₁ ∧
      (∀ t, ℵ₀ ≤ t → Signed (ProductOrder d₀) t (continuum A t) ∧
        Signed (ProductOrder d₁) t (continuum A t)) ∧
      CofinalFailure r (ProductOrder d₀) (ProductOrder d₁) ∧
      Side (ProductOrder d₀) r 1 ∧ Side (ProductOrder d₁) r (succ r) ∧
      (∀ l : Levels r,
        (∃ Y : Name (PosetRO (ProductOrder d₀)), ValReceiver l Y) ∧
        NamedValLower (ProductOrder d₁) l) ∧
      Joined A d₀ 1 ∧ Joined A d₁ (succ r) ∧ PairReceivers A d₀ d₁ := by
  obtain ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests,h₀,h₁⟩ :=
    matched_adapters gch hr α e small
  have big : 1 < r := one_lt_aleph0.trans
    ((show ℵ₀ ≤ α.card + ℵ₀ from le_add_self).trans_lt small)
  exact ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests,h₀,h₁,receivers big left right⟩

end IU1712.Stock
end
