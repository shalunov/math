import IU13BTowerCeiling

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


def FallAt (M : ZFCModel.{0}) (κ P T i ν θ : M.obj) :=
  ∃ f j, M.Map f T θ ∧ M.Map j M.omega (M.power (M.power P)) ∧
    (∀ n, M.mem n M.omega → M.mem (M.app j n) (M.app ν n)) ∧
    ∀ n, M.mem n M.omega → ∀ h g, M.Map h (M.app i n) κ → M.Map g (M.app i (M.succ n)) κ →
      M.sub h g → M.mem g (M.app j (M.succ n)) →
        M.mem (M.app f (M.ordered (M.succ n) g)) (M.app f (M.ordered n h))

theorem bounded_drop (c : Ceiling M T β)
    (a : Sequence M F d π ρ κ μ P S i ν) (p : M.Product F κ P)
    (t : M.Product M.omega (M.power P) T) :
    Drops M κ P T i ν ↔ FallAt M κ P T i ν β := by
  constructor
  · rintro ⟨θ,f,j,_,q,y,z,k⟩
    obtain ⟨E,r⟩ := M.relate T T (M.env f)
      (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 2) (s 1) y ∧ M.mem y x) (by int16410)
    change M.Rel T T E (fun u v => ∃ x y, M.atPair f u x ∧ M.atPair f v y ∧ M.mem y x) at r
    have u₀ : IU13B2.Dyadic.InternalTree.Rank M T E θ f := by
      refine ⟨q,?_⟩
      intro x y hx hy xy
      obtain ⟨_,_,e,l,b₀⟩ := (r.2 _ _ hx hy).mp xy
      rwa [map_at q e,map_at q l]
    obtain ⟨w,v₀⟩ := c.2 E r.1 fun ⟨_,e⟩ => excludes u₀ e
    refine ⟨w,j,v₀.1,y,z,?_⟩
    intro n b h g m₀ e l y₀
    have l₀ := a.typed p t b m₀
    have l₁ := a.typed p t (M.laws.infinity.1.2 _ b) e
    exact v₀.2 _ _ l₀ l₁ ((r.2 _ _ l₀ l₁).mpr
      ⟨_,_,(q.2 _ l₀).2,(q.2 _ l₁).2,k _ b _ _ m₀ e l y₀⟩)
  rintro ⟨f,j,m₀,q,y,z⟩
  exact ⟨β,f,j,c.1,m₀,q,y,z⟩

end IU13B1.Towers
