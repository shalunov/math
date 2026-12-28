import IU13BClockBuild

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


def Root (M : ZFCModel.{0}) (p : M.obj) :=
  ∃ z, (∀ x e u v, View M M.empty M.empty x e u v z) ∧ p = M.ordered z M.empty

theorem root (h' : Bundle M κ μ T P D η) : ∃ p, M.mem p D ∧ Root M p := by
  let t := M.ordered M.empty M.empty
  let z := M.ordered M.empty (M.ordered t t)
  have tr (x) : Wadge.part M M.empty x M.empty :=
    fun _ => ⟨fun l => (M.laws.empty_spec _ l).elim,And.left⟩
  have b' (x e u v) : View M M.empty M.empty x e u v z :=
    ⟨_,_,_,_,_,_,_,tr x,tr e,tr u,tr v,rfl,rfl,rfl,rfl⟩
  have s' : M.sub M.empty M.empty := fun _ hx => hx
  have hz := (h'.boards z).mpr (view_shape (b' M.empty _ _ _) M.laws.infinity.1.1
    (.inr ⟨id,rfl⟩) s' s')
  have m' : M.Map M.empty M.empty κ := ⟨fun _ j => (M.laws.empty_spec _ j).elim,
    fun _ j => (M.laws.empty_spec _ j).elim⟩
  exact ⟨_,h'.inside hz M.laws.infinity.1.1 m',z,b',rfl⟩

theorem begin_at (root₀ : Root M p) (al : Aligned M D κ x e u v h b) :
    M.app b M.empty = p := by
  obtain ⟨z,r',rfl⟩ := root₀
  obtain ⟨z',s,hz,rs,eq,_⟩ := al.2 _ M.laws.infinity.1.1
  have es : s = M.empty := M.laws.ext _ _ fun _ =>
    ⟨fun hs => (M.laws.empty_spec _ (rs.1.1 _ hs).choose_spec.1).elim,
      fun hs => (M.laws.empty_spec _ hs).elim⟩
  rw [eq,es,same_view hz (r' x e u v)]

end IU13B1.Clock
