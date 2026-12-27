import WeightedPrimes1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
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

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B} {flag : Bool}

def PrimeBySets (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Pos g) ∧
    ∀ g, GenericSet M Pos g → Bridge e₀ κ θ M g ∧
      (flag = true → HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ ∧ SetInitial (IU1794.Extension.Internal.Ordinary.U M Pos g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ →
        WeightResult M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ θ ∧
          ∃ F : FilterOn M Pos, (IU1794.Extension.Internal.Ordinary.U M Pos g).Equiv (extension F) ∧
            ∃ G : Generic M B, ∃ m : Interpretation G κ θ, Link e₀ F m ∧
              ∃ c : Frame (IU1794.Extension.Internal.Ordinary.U M Pos g) m, FiniteSupports c ∧ AllPrimes M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ θ)

theorem bySets (size : ℵ₀ ≤ θ) (h : CompleteBySets e₀ κ θ flag) :
    PrimeBySets e₀ κ θ flag := by
  unfold CompleteBySets at h
  unfold PrimeBySets
  filter_upwards [h,radiusClub e₀ κ θ,lawsClub e₀ κ θ,indexClub e₀ κ θ (labels θ) (labelSize size)]
    with M w rad laws r
  refine ⟨w.1,fun g hg => ?_⟩
  obtain ⟨b,co,u⟩ := w.2 _ hg
  refine ⟨b,co,fun guard => ?_⟩
  obtain ⟨wr,F,same,G,m,l,c,z,_⟩ := u guard
  obtain ⟨_,reg⟩ := r F G m l _ same
  exact ⟨wr,F,same,G,m,l,c,z,allPrimes wr z (fun N =>
    rad F G m l _ same N (ordinalDown wr.prior.prior.donor.minimum.omega)) (laws _ _ _ l) reg⟩

open scoped Ordinal

/-- The complete metrizable Boolean and arbitrary-prime arms of §17.9.5,
including the internal global weight bound and the full host list. -/
theorem ordinary_prime_guests_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        PrimeBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ PrimeBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ PrimeBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_complete_prime_17_9_5.{u}
  constructor
  · intro hg
    obtain ⟨a,w⟩ := jump hg
    exact ⟨a,bySets (aleph0_le_aleph _) w⟩
  intro κ hk hs hc
  obtain ⟨b,a,w⟩ := all κ hk hs hc
  have size := hc.le.trans (mu_le_theta κ.ord.cof)
  refine ⟨fun B _ h => ?_,a,bySets size w⟩
  obtain ⟨u,z⟩ := b B h
  exact ⟨u,bySets size z⟩

end IU1795.Ordinary.Size
end
