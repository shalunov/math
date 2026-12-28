import IU13BClockCounter

namespace IU13B1.Clock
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



theorem two_levels (c : M.Card κ) (u₀ : Ultra M κ μ)
    (wk : M.mem M.omega κ) (hx : M.mem X μ) :
    ∃ a b, Rising M a κ X ∧ Rising M b κ X ∧
      ∀ i j, M.mem i M.omega → M.mem j κ → M.mem (M.app a i) (M.app b j) := by
  obtain ⟨a,ra⟩ := long c.1 u₀ hx
  have lim := u₀.sets _ hx _ (ra.1.2 _ wk).1
  rcases u₀.decide _ (c.1.1 _ lim) with y|⟨Y,hy,m'⟩
  · obtain ⟨t,rt⟩ := long c.1 u₀ y
    have inj : M.InjOn t κ := by
      intro i j hi hj eq
      rcases c.1.2.2 _ _ hi hj with e'|ij|ji
      · exact e'
      · have l := rt.2 _ _ _ _ (rt.1.2 _ hi).2 (rt.1.2 _ hj).2 ij
        rw [eq] at l
        exact (not_self M _ l).elim
      have l := rt.2 _ _ _ _ (rt.1.2 _ hj).2 (rt.1.2 _ hi).2 ji
      rw [eq] at l
      exact (not_self M _ l).elim
    exact (smaller c lim ⟨t,rt.1,inj⟩).elim
  obtain ⟨Z,hz,s₁,s₂⟩ := u₀.inter _ _ hx hy
  obtain ⟨b,rb⟩ := long c.1 u₀ hz
  refine ⟨a,b,ra,rb.weaken s₁,?_⟩
  intro i j hi hj
  have l := ra.2 _ _ _ _ (ra.1.2 _ (c.1.1 _ wk _ hi)).2 (ra.1.2 _ wk).2 hi
  have t := (rb.1.2 _ hj).1
  rcases c.1.2.2 _ _ lim (u₀.sets _ hz _ t) with eq|ok|bad
  · exact eq ▸ l
  · exact (ord_mem c.1 (u₀.sets _ hz _ t)).1 _ ok _ l
  exact (m' _ (s₂ _ t) bad).elim

end IU13B1.Clock
