import IU13BClockFirst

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


def State (M : ZFCModel.{0}) (i x e u v p s : M.obj) :=
  ∃ z, View M i i x e u v z ∧ p = M.ordered z s

def Flag (M : ZFCModel.{0}) (o p : M.obj) (f₀ : M.obj → M.obj → M.obj → M.obj) :=
  ∃ i x e u v s, M.mem i o ∧ State M (M.succ i) x e u v p s ∧ M.mem i (f₀ e u v)

theorem agree {x' e' u' v' : M.obj}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (a' : State M (M.succ i) x e u v p s) (b' : State M (M.succ j) x' e' u' v' p t) :
    i = j ∧ (M.mem i e ↔ M.mem j e') ∧ (M.mem i u ↔ M.mem j u') ∧
      (M.mem i v ↔ M.mem j v') := by
  obtain ⟨z,⟨a,b,c,d,_,_,_,_,eb,uc,vd,rfl,rfl,rfl,rfl⟩,rfl⟩ := a'
  obtain ⟨z',⟨a',b',c',d',_,_,_,_,eb',uc',vd',rfl,rfl,rfl,rfl⟩,eq⟩ := b'
  obtain ⟨len,pack⟩ := ordered_inj (M := M) (ordered_inj (M := M) eq).1
  obtain rfl := M.succ_inj hi hj len
  obtain ⟨left,right⟩ := ordered_inj (M := M) pack
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) left
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) right
  have le := (M.mem_succ i i).mpr (.inr rfl)
  exact ⟨rfl,by simpa only [le,true_and] using (eb i).symm.trans (eb' i),
    by simpa only [le,true_and] using (uc i).symm.trans (uc' i),
    by simpa only [le,true_and] using (vd i).symm.trans (vd' i)⟩

end IU13B1.Clock
