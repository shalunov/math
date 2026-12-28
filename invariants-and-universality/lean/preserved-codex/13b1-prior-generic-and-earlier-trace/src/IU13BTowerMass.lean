import IU13BTowerGraphs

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


theorem monochrome (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (m : M.Map f A κ)
    (fin : M.AtMost A n) (hn : M.mem n M.omega) (R : M.obj) :
    ∃ X, M.mem X μ ∧ ∀ a b v z, Rising M a κ X → Rising M b κ X →
      M.Map v A κ → M.Map z A κ → Change M a f v → Change M b f z →
      (M.mem v R ↔ M.mem z R) := by
  obtain ⟨t,g,s,j,k,p,h⟩ := Towers.sort o m fin hn
  obtain ⟨S,c⟩ := coloring M R κ k
  obtain ⟨X,x₀,y⟩ := ramsey o u l w t j S
  refine ⟨X,x₀,?_⟩
  intro a b v z ia ib mv mz ea eb
  obtain ⟨r,r₀,r₁⟩ := compose_rising p ia
  obtain ⟨s₀,t₀,t₁⟩ := compose_rising p ib
  have fc := c r (widen r₀.1 (u.sets _ x₀)) _ mv (commute ia.1 h ea r₁)
  have sc := c s₀ (widen t₀.1 (u.sets _ x₀)) _ mz (commute ib.1 h eb t₁)
  exact fc.symm.trans ((y _ _ r₀ t₀).trans sc)

theorem decides (o : M.Ordinal κ) (u : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (m : M.Map f A κ)
    (fin : M.AtMost A n) (hn : M.mem n M.omega)
    (b : ∀ y, M.Map y A κ → (M.mem y S ↔ ¬M.mem y R)) :
    Big M κ μ A f R ∨ Big M κ μ A f S := by
  obtain ⟨X,x₀,y⟩ := monochrome o u l w m fin hn R
  obtain ⟨a,q⟩ := long o u x₀
  obtain ⟨v,d,r⟩ := compose m (widen q.1 (u.sets _ x₀))
  by_cases h : M.mem v R
  · exact .inl ⟨X,x₀,fun _ _ z j k => (y _ _ _ _ q z d j r k).mp h⟩
  exact .inr ⟨X,x₀,fun _ _ z j k => (b _ j).mpr (mt (y _ _ _ _ q z d j r k).mpr h)⟩

end IU13B1.Towers
