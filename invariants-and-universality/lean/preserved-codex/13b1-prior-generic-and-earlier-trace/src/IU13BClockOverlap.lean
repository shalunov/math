import IU13BClockEvents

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


theorem composite (pr : Change M q p r) (st : Change M t p s) (ut : Change M u q t)
    (mp : M.Map p n m) (mr : M.Map r n i) (mt : M.Map t m κ) : Change M u r s := by
  intro j y jy
  have jn := (pair_domain mr jy).1
  have pj := (mp.2 _ jn).2
  obtain ⟨a,qa,ra⟩ := pr _ _ pj
  obtain rfl := (map_at mr jy).symm.trans (map_at mr ra)
  obtain ⟨b,ub,tb⟩ := ut _ _ qa
  obtain ⟨d,td,sd⟩ := st _ _ pj
  obtain rfl := (map_at mt tb).symm.trans (map_at mt td)
  exact ⟨_,ub,sd⟩

theorem square (rp : Rising M p n m) (rq : Rising M q m i) (rr : Rising M r n i)
    (pr : Change M q p r)
    (l : Pullback M κ n m z z₀ p E R) (y : Pullback M κ m i z₀ z₁ q R S)
    (d' : Pullback M κ n i z z₁ r E J) (ru : Rising M u i κ) :
    M.atPair S z₁ u ↔ M.atPair J z₁ u := by
  obtain ⟨t,rt,ut⟩ := compose_rising rq ru
  obtain ⟨s,rs,st⟩ := compose_rising rp rt
  have c' := composite pr st ut rp.1 rr.1 rt.1
  exact (y _ _ rt ru ut).symm.trans ((l _ _ rs rt st).symm.trans (d' _ _ rs ru c'))

end IU13B1.Clock
