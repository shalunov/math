import PresentationTests1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

/-- Scoped host normalization, including the test and product consequences
on the same ordinary carrier. No assertion of existence of guest groups. -/
structure HostResult (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) : Prop where
  prior : ProductResult M V κ θ
  clock : Nonempty (Clock (segment M ℵ₀))
  ordinary : ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    ∃ C : ResultCode M V κ Rl, ∀ N : Clock (segment M ℵ₀), ∀ J ∈ segment M (2 ^ κ),
      ∀ L Y, Presentations V N (segment M κ) J L Y →
        ∃ H : Hosts V, Normalized C J L Y H ∧ rosterObstruction C H θ J L Y

theorem hostResult (r : ProductResult M V κ θ) : HostResult M V κ θ := by
  obtain ⟨B,hb,G,m,c⟩ := r.donor.frame
  obtain ⟨Rl,hr,hp,bij,C,all⟩ := r.ordinary
  refine ⟨r,clockOf r.donor.minimum,Rl,hr,hp,bij,C,fun N J hj L Y rows => ?_⟩
  have j := c.down (r.donor.cardinals _ (by simp)) hj
  obtain ⟨H,g⟩ := normalizeHosts c C r.donor.minimum.kappa j rows
  exact ⟨H,g,g.obstruction (all H J hj)⟩

variable {P : Type u} [Preorder P] {e : Presentation P B}

def HostsBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (b : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (b = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (b = true ∨ HasContinuum M (U M P g) κ → HostResult M (U M P g) κ θ)

theorem hostsBySets {b : Bool} (h : ProductsBySets e κ θ b) : HostsBySets e κ θ b := by
  unfold HostsBySets
  unfold ProductsBySets at h
  filter_upwards [h] with M hm
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,r⟩ := hm.2 g hg
  exact ⟨br,hc,fun h' => hostResult (r h')⟩

open scoped Ordinal

theorem ordinary_host_normalization_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        HostsBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ HostsBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ HostsBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_product_obstruction_17_9_5.{u}
  constructor
  · intro h
    obtain ⟨k,s⟩ := jump h
    exact ⟨k,hostsBySets s⟩
  intro κ hk hs hc
  obtain ⟨b,k,s⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,k,hostsBySets s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,hostsBySets t⟩

end IU1795.Ordinary.Normalize
end
