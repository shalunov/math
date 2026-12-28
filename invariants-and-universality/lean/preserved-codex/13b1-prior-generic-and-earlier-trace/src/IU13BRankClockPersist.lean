import IU13BRankClockPack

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

def Remains (M : ZFCModel.{0}) (b : M.obj) :=
  ∀ n m y, M.mem n M.omega → M.mem m M.omega → M.sub n m →
    Shown M b n y → Shown M b m y

theorem remains (e : Stores M b g) : Remains M b := by
  intro n m y hn hm s h
  obtain ⟨j,hj,t⟩ := (displays e hn y).mp h
  exact (displays e hm y).mpr ⟨j,s _ hj,t⟩

def Carried (M : ZFCModel.{0}) (F d κ b x : M.obj) :=
  ∃ f, Falling M F d x κ f ∧ ∀ i, M.mem i F →
    ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j M.omega → M.mem n j →
      Shown M b j (M.app f i)

theorem carry (sub : M.sub X κ) (rl : Rising M l κ X) (mg : M.Map g M.omega κ)
    (mw : M.Map w M.omega X) (jw : Change M l g w) (st : Stores M b w)
    (list : Lists M F f g) (f₀ : Falling M F d x κ f) :
    Carried M F d κ b x := by
  obtain ⟨a,m,e⟩ := Towers.compose f₀.1 rl.1
  refine ⟨a,⟨widen m sub,?_⟩,?_⟩
  · intro s t hs ht ps pt c
    rw [e.equal f₀.1 rl.1 m ht,e.equal f₀.1 rl.1 m hs]
    exact rl.2 _ _ _ _ (rl.1.2 _ (f₀.1.2 _ ht).1).2 (rl.1.2 _ (f₀.1.2 _ hs).1).2
      (f₀.2 _ _ hs ht ps pt c)
  intro i hi
  obtain ⟨n,hn,h⟩ := list i hi
  refine ⟨n,hn,?_⟩
  intro j hj hnj
  have eq : M.app w n = M.app a i := by
    rw [jw.equal mg rl.1 mw hn,e.equal f₀.1 rl.1 m hi,h]
  exact (displays st hj _).mpr ⟨n,hnj,eq ▸ (mw.2 n hn).2⟩

end IU13B1.RankClock
