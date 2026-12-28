import IU13BTowerColumns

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


def Declines (M : ZFCModel.{0}) (o A d x g : M.obj) :=
  ∀ s t, M.mem s A → M.mem t A → present M d x s → present M d x t → child M o s t →
    ∀ a b, M.atPair g s a → M.atPair g t b → M.mem b a

def Demand (M : ZFCModel.{0}) (o D A d x R : M.obj) :=
  ∀ g, M.mem g R ↔ M.mem g D ∧ Declines M o A d x g

theorem demands (l : M.Map i M.omega (M.power F)) (κ d x : M.obj) :
    ∃ P j, M.Product F κ P ∧ M.Map j M.omega (M.power (M.power P)) ∧
      ∀ n, M.mem n M.omega → Demand M M.omega (M.power P) (M.app i n) d x (M.app j n) := by
  obtain ⟨P,p⟩ := M.cartesian F κ
  obtain ⟨_,r⟩ := M.relate M.omega (M.power (M.power P))
    (push i (push M.omega (push (M.power P) (push d (M.env x)))))
    (fun s => ∃ A, M.atPair (s 2) (s 0) A ∧ Demand M (s 3) (s 4) A (s 5) (s 6) (s 1))
    (by unfold Demand Declines present child; sets16410)
  change M.Rel _ _ _ (fun n R => ∃ A, M.atPair i n A ∧ Demand M M.omega (M.power P) A d x R) at r
  obtain ⟨j,m,h⟩ := select r (by
    intro n b
    obtain ⟨R,u⟩ := M.cut (M.power P) (push M.omega (push (M.app i n) (push d (M.env x))))
      (fun e => Declines M (e 1) (e 2) (e 3) (e 4) (e 0))
      (by unfold Declines present child; sets16410)
    exact ⟨R,(M.laws.power_spec _ _).mpr (fun _ t => ((u _).mp t).1),_,(l.2 _ b).2,u⟩)
  refine ⟨P,j,p,m,?_⟩
  intro n b
  obtain ⟨_,y,z⟩ := h _ b
  rwa [map_at l y]

end IU13B1.Towers
