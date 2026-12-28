import IU13BTowerFailed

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


def Threaded (M : ZFCModel.{0}) (F P κ i ν : M.obj) :=
  ∀ j, M.Map j M.omega (M.power (M.power P)) →
    (∀ n, M.mem n M.omega → M.mem (M.app j n) (M.app ν n)) →
      ∃ g, M.Map g F κ ∧ ∀ n, M.mem n M.omega →
        ∃ h, M.Map h (M.app i n) κ ∧ M.sub h g ∧ M.mem h (M.app j n)

theorem no_drop (a : Sequence M F d π ρ κ μ P S i ν) (p : M.Product F κ P)
    (t : M.Product M.omega (M.power P) T) (l : Threaded M F P κ i ν) : ¬Drops M κ P T i ν := by
  rintro ⟨θ,f,j,_,m₀,k,e,v₀⟩
  obtain ⟨g,b,r⟩ := l j k e
  obtain ⟨B,h₀⟩ := M.cut θ (push M.omega (push i (push κ (push g (M.env f)))))
    (fun s => ∃ n A h z, M.mem n (s 1) ∧ M.atPair (s 2) n A ∧ M.Map h A (s 3) ∧
      M.sub h (s 4) ∧ z = M.ordered n h ∧ M.atPair (s 5) z (s 0)) (by sets16410)
  change ∀ y, M.mem y B ↔ M.mem y θ ∧ ∃ n A h z, M.mem n M.omega ∧ M.atPair i n A ∧
    M.Map h A κ ∧ M.sub h g ∧ z = M.ordered n h ∧ M.atPair f z y at h₀
  have take (n h) (w₀ : M.mem n M.omega) (u₀ : M.Map h (M.app i n) κ) (s : M.sub h g) :
      M.mem (M.app f (M.ordered n h)) B := by
    obtain ⟨q,y⟩ := m₀.2 _ (a.typed p t w₀ u₀)
    exact (h₀ _).mpr ⟨q,n,_,h,_,w₀,(a.1.2 _ w₀).2,u₀,s,rfl,y⟩
  obtain ⟨_,h,e₀,_⟩ := r _ M.laws.infinity.1.1
  obtain ⟨y,j₀,z₀⟩ := M.laws.foundation B (nonempty_set (take _ _ M.laws.infinity.1.1 h e₀))
  obtain ⟨_,n,_,h,_,w₀,c₀,u₀,s,rfl,t₀⟩ := (h₀ _).mp j₀
  obtain rfl := map_at a.1 c₀
  have q := M.laws.infinity.1.2 _ w₀
  obtain ⟨v,y₀,z,k₀⟩ := r _ q
  have sub : M.sub h v := by
    intro x hx
    obtain ⟨a₀,c,rfl⟩ := u₀.1 _ hx
    have vy := (y₀.2 _ (a.next w₀ _ c)).2
    rw [←map_at b (s _ hx),map_at b (z _ vy)]
    exact vy
  rw [←map_at m₀ t₀] at z₀
  exact z₀ _ (v₀ _ w₀ _ _ u₀ y₀ sub k₀) (take _ _ q y₀ z)

end IU13B1.Towers
