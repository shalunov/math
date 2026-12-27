import InternalReals1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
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

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B} {flag : Bool}

def Extended (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (flag : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Pos g) ∧
    ∀ g, GenericSet M Pos g → Bridge e₀ κ θ M g ∧
      (flag = true → HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ ∧
        SetInitial (IU1794.Extension.Internal.Ordinary.U M Pos g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (IU1794.Extension.Internal.Ordinary.U M Pos g) κ →
        let V := IU1794.Extension.Internal.Ordinary.U M Pos g
        WeightResult M V κ θ ∧
          ∃ F : FilterOn M Pos, V.Equiv (extension F) ∧
            ∃ G : Generic M B, ∃ m : Interpretation G κ θ, Link e₀ F m ∧
              ∃ c : Frame V m, FiniteSupports c ∧ AllPrimes M V κ θ ∧
                ∀ N : Clock (segment M ℵ₀), CodedLine V N)

theorem extendField (h : PrimeBySets e₀ κ θ flag) : Extended e₀ κ θ flag := by
  unfold PrimeBySets at h
  unfold Extended
  filter_upwards [h,fieldClub e₀ κ θ] with M w line
  refine ⟨w.1,fun g hg => ?_⟩
  obtain ⟨b,co,u⟩ := w.2 _ hg
  refine ⟨b,co,fun guard => ?_⟩
  obtain ⟨wr,F,same,G,m,l,c,z,a⟩ := u guard
  have s := wr.prior.prior.donor
  exact ⟨wr,F,same,G,m,l,c,z,a,line _ _ _ l _ same c (s.cardinals _ (by simp))
    (ordinalDown s.minimum.omega)⟩

open scoped Ordinal

theorem ordinary_scalar_line_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        Extended (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ Extended (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ Extended (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_prime_guests_17_9_5.{u}
  constructor
  · intro hg
    obtain ⟨a,w⟩ := jump hg
    exact ⟨a,extendField w⟩
  intro κ hk hs hc
  obtain ⟨b,a,w⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,a,extendField w⟩
  obtain ⟨u,z⟩ := b B h
  exact ⟨u,extendField z⟩

end IU1795.Ordinary.Scalar
end
