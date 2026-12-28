import IU13BRankClockSchedule

namespace IU13B1.RankClock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

theorem high (o : M.Ordinal κ) (rg : Rising M a κ X) (mg : M.Map g M.omega κ)
    (inj : M.InjOn g M.omega) :
    ∃ h, M.Map h M.omega X ∧ M.InjOn h M.omega ∧ Change M a g h := by
  obtain ⟨h,m,j⟩ := Towers.compose mg rg.1
  refine ⟨h,m,?_,j⟩
  intro i k hi hk eq
  rw [j.equal mg rg.1 m hi,j.equal mg rg.1 m hk] at eq
  apply inj _ _ hi hk
  have s := (mg.2 _ hi).1
  have t := (mg.2 _ hk).1
  rcases o.2.2 _ _ s t with e|e|e
  · exact e
  · have a₀ := rg.2 _ _ _ _ (rg.1.2 _ s).2 (rg.1.2 _ t).2 e
    rw [eq] at a₀
    exact (not_self M _ a₀).elim
  have a₀ := rg.2 _ _ _ _ (rg.1.2 _ t).2 (rg.1.2 _ s).2 e
  rw [eq] at a₀
  exact (not_self M _ a₀).elim

def Stores (M : ZFCModel.{0}) (b g : M.obj) :=
  ∀ n, M.mem n M.omega → ∃ z s, M.app b (M.succ n) = M.ordered z s ∧
    Layout M M.empty s n g

def Shown (M : ZFCModel.{0}) (b n y : M.obj) :=
  ∃ z s, M.app b (M.succ n) = M.ordered z s ∧ After M M.empty s y

theorem displays (e : Stores M b g) (hn : M.mem n M.omega) (y : M.obj) :
    Shown M b n y ↔ ∃ j, M.mem j n ∧ M.atPair g j y := by
  obtain ⟨z,s,h,k⟩ := e n hn
  refine Iff.trans ?_ (k y)
  constructor
  · rintro ⟨z',s',a',r⟩
    have t := (ordered_inj (M := M) (a'.symm.trans h)).2
    exact t ▸ r
  exact fun t => ⟨z,s,h,t⟩

end IU13B1.RankClock
