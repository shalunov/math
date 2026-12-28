import IU13BViewsSigned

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


def Success (M : ZFCModel.{0}) (h x e u v i X : M.obj) :=
  ∀ z, View M i i x e u v z → ∀ E, M.atPair h z E →
    ∀ s, Rising M s i X → M.atPair E z s

theorem same_view {z'} (v₁ : View M i i x e u v z) (v₂ : View M i i x e u v z') : z = z' := by
  obtain ⟨_,_,_,_,_,_,_,p,q,r,s,rfl,rfl,rfl,rfl⟩ := v₁
  obtain ⟨_,_,_,_,_,_,_,p',q',r',s',rfl,rfl,rfl,rfl⟩ := v₂
  rw [part_unique p p',part_unique q q',part_unique r r',part_unique s s']

theorem view_len (v₁ : View M i i x e u v z) : Length M z i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,j'⟩ := v₁
  exact ⟨_,j'⟩

theorem Bundle.common (h' : Bundle M κ μ T P D η)
    (u₀ : Ultra M κ μ) (w₀ : M.mem M.omega κ)
    (su : M.sub u e) (sv : M.sub v e) (x : M.obj)
    (mh : M.Map h T (M.power D)) (events : ∀ z, M.mem z T → M.atPair η z (M.app h z)) :
    ∃ X, M.mem X μ ∧ ∀ i, M.mem i M.omega → Success M h x e u v i X := by
  obtain ⟨_,r'⟩ := M.relate M.omega μ (push h (push x (push e (push u (M.env v)))))
    (fun s => Success M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold Success View Wadge.part Rising; sets16410)
  change M.Rel M.omega μ _ (Success M h x e u v) at r'
  obtain ⟨f,mf,b'⟩ := select r' (by
    intro n hn
    obtain ⟨z,hz⟩ := view_exists hn hn x e u v
    have hz' := (h'.boards _).mpr (view_shape hz hn (.inr ⟨id,rfl⟩) su sv)
    have sub := (M.laws.power_spec _ _).mp (mh.2 _ hz').1
    obtain ⟨X,a',k'⟩ := (h'.row hz' (view_len hz) sub).mp (events _ hz')
    refine ⟨_,a',?_⟩
    intro z' j' E he
    obtain rfl := same_view hz j'
    rw [←map_at mh he]
    exact k')
  obtain ⟨X,mx,j'⟩ := u₀.complete _ _ w₀ mf
  refine ⟨_,mx,?_⟩
  intro i hi z hz E he s rs
  exact b' i hi z hz E he s
    (rs.weaken (j' _ hi))

end IU13B1.Views
