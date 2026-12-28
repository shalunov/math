import IU13BTowerSort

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


theorem compose_rising (p : Rising M s t κ) (q : Rising M a κ X) :
    ∃ u, Rising M u t X ∧ Change M a s u := by
  obtain ⟨u,m,h⟩ := compose p.1 q.1
  refine ⟨u,⟨m,?_⟩,h⟩
  intro i j w z l r o
  obtain ⟨v,l₀,l₁⟩ := h _ _ (p.1.2 _ (pair_domain m l).1).2
  obtain ⟨y,r₀,r₁⟩ := h _ _ (p.1.2 _ (pair_domain m r).1).2
  rw [←map_at m l,←map_at m r,map_at m l₁,map_at m r₁]
  exact q.2 _ _ _ _ l₀ r₀ (p.2 _ _ _ _ (p.1.2 _ (pair_domain m l).1).2
    (p.1.2 _ (pair_domain m r).1).2 o)

theorem commute (q : M.Map a κ X) (p : Change M s g f)
    (r : Change M a f y) (v : Change M a s u) : Change M u g y := by
  intro i z l
  obtain ⟨c,k,b⟩ := p _ _ l
  obtain ⟨j₁,x₀,z₀⟩ := r _ _ b
  obtain ⟨j₂,x₁,z₁⟩ := v _ _ k
  obtain rfl := (map_at q x₀).symm.trans (map_at q x₁)
  exact ⟨_,z₁,z₀⟩

theorem coloring (M : ZFCModel.{0}) {t A g : M.obj} (R κ : M.obj) (m : M.Map g A t) :
    ∃ S, ∀ u, M.Map u t κ → ∀ v, M.Map v A κ → Change M u g v →
      (M.mem u S ↔ M.mem v R) := by
  obtain ⟨T,d⟩ := M.map_space t κ
  obtain ⟨S,s⟩ := M.cut T (push R (push g (push A (M.env κ))))
    (fun b => ∃ y, M.mem y (b 1) ∧ M.Map y (b 3) (b 4) ∧ Change M (b 0) (b 2) y)
    (by unfold Change; sets16410)
  refine ⟨S,?_⟩
  intro u l v b w
  rw [s]
  constructor
  · rintro ⟨_,y,r,j,k⟩
    exact (Change.unique k w m l j b) ▸ r
  exact fun z => ⟨(d _).mpr l,v,z,b,w⟩

end IU13B1.Towers
