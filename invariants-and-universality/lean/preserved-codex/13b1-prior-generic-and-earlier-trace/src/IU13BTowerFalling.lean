import IU13BTowerOrdered

namespace IU13B1.Towers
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


def Realizes (M : ZFCModel.{0}) (F d x κ W : M.obj) :=
  ∀ β i j Y, M.mem β κ → M.Map i β (M.power F) → M.Map j β Y →
    (∀ n, M.mem n β → M.atPair W (M.app i n) (M.app j n)) →
    ∃ g, Falling M F d x κ g ∧
      ∀ n, M.mem n β → ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n)

theorem realizes (o : M.Ordinal κ) (u : Ultra M κ μ)
    (h : Falling M F d x κ f) (c : Codes M F κ μ f W) : Realizes M F d x κ W := by
  intro β i j Y b l m k₀
  obtain ⟨P,_,z⟩ := c
  have r (n) (n₀ : M.mem n β) : At M κ μ (M.app i n) f (M.app j n) := by
    have a₀ := k₀ _ n₀
    obtain ⟨_,_,x₀,x₁,e⟩ := z.1 _ a₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact (z.2 _ _ x₀ x₁).mp a₀
  obtain ⟨a,v,t₀⟩ := uniform o u b l m r
  obtain ⟨g,q,y⟩ := compose h.1 v.1
  refine ⟨_,⟨q,?_⟩,t₀ _ q y⟩
  intro s t hs ht x₀ x₁ e
  rw [y.equal h.1 v.1 q ht,y.equal h.1 v.1 q hs]
  exact v.2 _ _ _ _ (v.1.2 _ (h.1.2 _ ht).1).2 (v.1.2 _ (h.1.2 _ hs).1).2
    (h.2 _ _ hs ht x₀ x₁ e)

def Rated (M : ZFCModel.{0}) (F d x κ μ : M.obj) :=
  ∃ f W, Falling M F d x κ f ∧ Codes M F κ μ f W ∧ Laws M F κ μ f ∧ Realizes M F d x κ W

theorem rated (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) : Rated M F d x κ μ ↔ ∃ f, Falling M F d x κ f := by
  refine ⟨fun ⟨f,_,a,_⟩ => ⟨_,a⟩,?_⟩
  rintro ⟨f,a⟩
  obtain ⟨W,c⟩ := codes M F κ μ f
  exact ⟨f,W,a,c,laws o u l w a.1,realizes o u a c⟩

end IU13B1.Towers
