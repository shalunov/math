import IU13BClockOutput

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


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}


def Aligned (M : ZFCModel.{0}) (D κ x e u v h b : M.obj) :=
  M.Map b M.omega D ∧ ∀ i, M.mem i M.omega → ∃ z s,
    View M i i x e u v z ∧ Rising M s i κ ∧ M.app b i = M.ordered z s ∧
    M.mem (M.app b i) (M.app h z)

theorem build (h' : Bundle M κ μ T P D η) (c : M.Card κ) (u₀ : Ultra M κ μ)
    (w₀ : M.mem M.omega κ) (su : M.sub u e) (sv : M.sub v e)
    (mh : M.Map h T (M.power D)) (hx : M.mem X μ)
    (good : ∀ i, M.mem i M.omega → Success M h x e u v i X)
    (mf : M.Map f M.omega M.omega) :
    ∃ a b, Rising M a κ X ∧ Aligned M D κ x e u v h b ∧ ∀ i, M.mem i M.omega →
      M.mem M.empty i → Reading M M.empty (M.app b i) (M.app a (M.app f i)) := by
  obtain ⟨a,y',ra,ry,high⟩ := two_levels c u₀ w₀ hx
  obtain ⟨_,rel⟩ := M.relate M.omega D
    (push x (push e (push u (push v (push X (push f (push a (M.env M.empty))))))))
    (fun t => ∃ z s n y, View M (t 0) (t 0) (t 2) (t 3) (t 4) (t 5) z ∧
      Rising M s (t 0) (t 6) ∧ M.atPair (t 7) (t 0) n ∧ M.atPair (t 8) n y ∧
      (M.mem (t 9) (t 0) → M.atPair s (t 9) y) ∧ t 1 = M.ordered z s)
    (by unfold View Wadge.part Rising; sets16410)
  change M.Rel M.omega D _ (fun i p => ∃ z s n y, View M i i x e u v z ∧
    Rising M s i X ∧ M.atPair f i n ∧ M.atPair a n y ∧
    (M.mem M.empty i → M.atPair s M.empty y) ∧ p = M.ordered z s) at rel
  have low (i) (hi : M.mem i M.omega) := c.1.1 _ w₀ _ (mf.2 _ hi).1
  obtain ⟨b,mb,rr⟩ := select rel (by
    intro i hi
    obtain ⟨z,hz⟩ := view_exists hi hi x e u v
    have hz' := (h'.boards _).mpr (view_shape hz hi (.inr ⟨id,rfl⟩) su sv)
    obtain ⟨s,rs,e₀⟩ := front ry (shorter c.1 w₀ hi) (ra.1.2 _ (low i hi)).1 (fun j hj => high _ j (mf.2 _ hi).1 hj)
    exact ⟨_,h'.inside hz' hi (rs.weaken (u₀.sets _ hx)).1,z,s,_,_,hz,rs,
      (mf.2 _ hi).2,(ra.1.2 _ (low i hi)).2,e₀,rfl⟩)
  refine ⟨a,b,ra,⟨mb,?_⟩,?_⟩
  · intro i hi
    obtain ⟨z,s,_,_,hz,rs,_,_,_,eq⟩ := rr i hi
    have hz' := (h'.boards _).mpr (view_shape hz hi (.inr ⟨id,rfl⟩) su sv)
    exact ⟨z,s,hz,rs.weaken (u₀.sets _ hx),eq,
      by rw [eq]; exact good _ hi _ hz _ (mh.2 _ hz').2 _ rs⟩
  intro i hi vi
  obtain ⟨z,s,_,_,hz,rs,j',k',e₀,eq⟩ := rr i hi
  rw [map_at mf j',map_at ra.1 k']
  exact reports ⟨z,hz,eq⟩ rs.1 (e₀ vi)

end IU13B1.Clock
