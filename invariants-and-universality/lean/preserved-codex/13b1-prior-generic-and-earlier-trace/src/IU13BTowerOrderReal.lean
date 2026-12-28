import IU13BTowerCardinals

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

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


def Diagram (M : ZFCModel.{0}) (d π ρ A f : M.obj) :=
  ∀ i j, M.mem i A → M.mem j A →
    (M.mem (M.app f i) (M.app f j) ↔ Bit M π ρ (M.app d i) (M.app d j))

theorem record (k : Grid M π) (d₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (m : M.Map f F κ) : ∃ ρ, real M ρ ∧ Diagram M d π ρ F f := by
  obtain ⟨P,o,y,z⟩ := k
  obtain ⟨ρ,h⟩ := M.cut M.omega (push d (push π (M.env f)))
    (fun t => ∃ i j x y a b, M.atPair (t 1) i x ∧ M.atPair (t 1) j y ∧
      M.atPair (t 3) i a ∧ M.atPair (t 3) j b ∧ M.mem a b ∧ Address M (t 2) x y (t 0))
    (by unfold Address; int16410)
  refine ⟨ρ,(M.laws.power_spec _ _).mpr (fun _ i => ((h _).mp i).1),?_⟩
  intro i j a b
  have ij := (o _).mpr ⟨_,_,(d₀.2 _ a).1,(d₀.2 _ b).1,rfl⟩
  constructor
  · intro e₀
    have t := address_iff.mpr (y.2 _ ij).2
    exact ⟨_,(h _).mpr ⟨(y.2 _ ij).1,_,_,_,_,_,_,(d₀.2 _ a).2,(d₀.2 _ b).2,
      (m.2 _ a).2,(m.2 _ b).2,e₀,t⟩,t⟩
  rintro ⟨w,h₀,t⟩
  obtain ⟨_,l,r,v₁,v₂,z₁,z₂,dx,dy,x₁,x₂,p,e⟩ := (h _).mp h₀
  have g := address_iff.mp e
  obtain ⟨u₁,u₂⟩ := ordered_inj (M := M)
    (z _ _ ij (pair_domain y g).1 ((map_at y (address_iff.mp t)).trans (map_at y g).symm))
  obtain rfl := di _ _ a (pair_domain d₀ dx).1 (u₁.trans (map_at d₀ dx).symm)
  obtain rfl := di _ _ b (pair_domain d₀ dy).1 (u₂.trans (map_at d₀ dy).symm)
  rw [map_at m x₁,map_at m x₂]
  exact p

theorem Diagram.sub (l : Diagram M d π ρ F f) (s : M.sub A F) (e : M.Map f F κ)
    (m : M.Map g A κ) (v : M.sub g f) : Diagram M d π ρ A g := by
  intro i j a b
  rw [← map_at e (v _ (m.2 _ a).2),←map_at e (v _ (m.2 _ b).2)]
  exact l _ _ (s _ a) (s _ b)

end IU13B1.Towers
