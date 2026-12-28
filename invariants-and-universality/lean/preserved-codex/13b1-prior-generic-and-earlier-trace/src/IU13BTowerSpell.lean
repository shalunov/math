import IU13BTowerCount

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


theorem spell (m : M.Map d F M.omega) (j : M.InjOn d F) (t : M.Onto d F M.omega)
    (h : Slice M F d n A) (b : M.mem n M.omega) (e : M.Map f A M.omega) :
    ∃ v, M.Map v n M.omega ∧ Spelling M d A v f := by
  obtain ⟨_,r⟩ := M.relate n M.omega (push d (M.env f))
    (fun q => ∃ i, M.atPair (q 2) i (q 0) ∧ M.atPair (q 3) i (q 1)) (by int16410)
  change M.Rel _ _ _ (fun x y => ∃ i, M.atPair d i x ∧ M.atPair f i y) at r
  obtain ⟨v,l,s⟩ := select r (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := t _ (M.omega_ord.1 _ b _ hx)
    have a := (h i).mpr ⟨hi,_,(m.2 _ hi).2,hx⟩
    exact ⟨_,(e.2 _ a).1,_,(m.2 _ hi).2,(e.2 _ a).2⟩)
  refine ⟨v,l,?_⟩
  intro i x hi dx y fy
  obtain ⟨hi₀,_,di,u₀⟩ := (h _).mp hi
  have hx : M.mem x n := (map_at m di).symm.trans (map_at m dx) ▸ u₀
  obtain ⟨q,a,c⟩ := s _ hx
  obtain rfl := j _ _ (pair_domain m a).1 hi₀ ((map_at m a).trans (map_at m dx).symm)
  rw [←map_at e fy,map_at e c]
  exact (l.2 _ hx).2

end IU13B1.Towers
