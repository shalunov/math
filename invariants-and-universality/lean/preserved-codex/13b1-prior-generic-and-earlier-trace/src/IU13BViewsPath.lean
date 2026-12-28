import IU13BViewsMany

namespace IU13B1.Views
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


def Walk (M : ZFCModel.{0}) (κ D x e u v h a b : M.obj) :=
  M.Map b M.omega D ∧ ∀ i, M.mem i M.omega → ∀ z, View M i i x e u v z →
    M.mem (M.app b i) (M.app h z) ∧
    ∃ s, Rising M s i κ ∧ M.sub s a ∧ M.app b i = M.ordered z s

theorem Bundle.walk (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (w₀ : M.mem M.omega κ)
    (su : M.sub u e) (sv : M.sub v e) (mh : M.Map h T (M.power D))
    (hx : M.mem X μ) (ra : Rising M a κ X)
    (k' : ∀ i, M.mem i M.omega → Success M h x e u v i X) :
    ∃ b, Walk M κ D x e u v h a b := by
  obtain ⟨_,r'⟩ := M.relate M.omega D
    (push x (push e (push u (push v (push a (M.env X))))))
    (fun t => ∃ z s, View M (t 0) (t 0) (t 2) (t 3) (t 4) (t 5) z ∧
      Rising M s (t 0) (t 7) ∧ M.sub s (t 6) ∧ t 1 = M.ordered z s)
    (by unfold View Wadge.part Rising; sets16410)
  change M.Rel M.omega D _ (fun i y => ∃ z s, View M i i x e u v z ∧
      Rising M s i X ∧ M.sub s a ∧ y = M.ordered z s) at r'
  obtain ⟨b',m',q'⟩ := select r' (by
    intro i hi
    obtain ⟨z,hz⟩ := view_exists hi hi x e u v
    obtain ⟨s,rs,ss⟩ := slice ra (shorter o w₀ hi)
    have hz' := (h'.boards _).mpr (view_shape hz hi (.inr ⟨id,rfl⟩) su sv)
    exact ⟨_,h'.inside hz' hi (rs.weaken (u₀.sets _ hx)).1,z,s,hz,rs,ss,rfl⟩)
  refine ⟨b',m',?_⟩
  intro i hi z hz
  obtain ⟨z',s,hz',rs,ss,d'⟩ := q' _ hi
  obtain rfl := same_view hz hz'
  have hz₀ := (h'.boards _).mpr (view_shape hz hi (.inr ⟨id,rfl⟩) su sv)
  exact ⟨d'.symm ▸ k' _ hi _ hz _ (mh.2 _ hz₀).2 _ rs,s,rs.weaken (u₀.sets _ hx),ss,d'⟩

theorem Walk.nested {i' z'} (p' : Walk M κ D x e u v h a b) (ra : Rising M a κ X)
    (hi : M.mem i M.omega) (hi' : M.mem i' M.omega) (sub : M.sub i i')
    (v₁ : View M i i x e u v z) (v₂ : View M i' i' x e u v z') :
    ∃ s t, M.app b i = M.ordered z s ∧ M.app b i' = M.ordered z' t ∧ M.sub s t := by
  obtain ⟨_,s,rs,ss,e₀⟩ := p'.2 _ hi _ v₁
  obtain ⟨_,t,rt,st,e₁⟩ := p'.2 _ hi' _ v₂
  refine ⟨s,t,e₀,e₁,?_⟩
  intro y hy
  obtain ⟨j',m',rfl⟩ := rs.1.1 _ hy
  have m₁ := rt.1.2 _ (sub _ m')
  rw [←map_at ra.1 (ss _ (rs.1.2 _ m').2),map_at ra.1 (st _ m₁.2)]
  exact m₁.2

end IU13B1.Views
