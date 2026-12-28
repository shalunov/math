import IU13BViewsScale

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


theorem restrict_equiv (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (ht : M.mem t M.omega) (hn : M.mem n M.omega)
    (sub : M.sub t n) (test : ∀ r s, Rising M r t κ → Rising M s n κ → M.sub r s →
      (M.atPair R z₀ r ↔ M.atPair E z s)) :
    Mass M μ z₀ t R ↔ Mass M μ z n E := by
  constructor
  · rintro ⟨X,k',h⟩
    refine ⟨_,k',?_⟩
    intro s y'
    obtain ⟨r,j,e'⟩ := slice y' sub
    exact (test _ _ (j.weaken (u₀.sets _ k')) (y'.weaken (u₀.sets _ k')) e').mp (h _ j)
  rintro ⟨Y,hY,h⟩
  apply census o u₀ l w ht
  intro X hX
  obtain ⟨Z,c,d',sub'⟩ := u₀.inter _ _ hX hY
  obtain ⟨a,v'⟩ := long o u₀ c
  obtain ⟨s,y',_⟩ := slice v' (shorter o w hn)
  obtain ⟨r,j,e'⟩ := slice y' sub
  exact ⟨r,j.weaken d',(test _ _ (j.weaken (u₀.sets _ c))
    (y'.weaken (u₀.sets _ c)) e').mpr (h _ (y'.weaken sub'))⟩

theorem Bundle.labels_at (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w : M.mem M.omega κ) (hz : M.mem z T) (ln : Length M z n)
    (hn : M.mem n M.omega) (e' : M.Map f A κ) (fin : M.AtMost A n) :
    ∃ p, M.Map p A n ∧ ∀ R, ∃ E, M.sub E D ∧ Pulls M z n κ A p R E ∧
      (M.atPair η z E ↔ Big M κ μ A f R) := by
  obtain ⟨t,p,ht,sub,h⟩ := scale o e' fin hn
  have mp := widen h.1 sub
  refine ⟨p,mp,?_⟩
  intro R
  obtain ⟨E,d',t₁⟩ := h'.event hz hn mp R
  obtain ⟨S,_,t₂⟩ := h'.event hz ht h.1 R
  have pr (r s) (mr : Rising M r t κ) (ms : Rising M s n κ) (rs : M.sub r s) :
      M.atPair S z r ↔ M.atPair E z s := by
    obtain ⟨g,m',y'⟩ := compose h.1 mr.1
    exact (t₂ r g mr m' y').trans (t₁ s g ms m' (by
      intro i x j'
      obtain ⟨v,k',b'⟩ := y' _ _ j'
      exact ⟨v,rs _ k',b'⟩)).symm
  exact ⟨E,d',t₁,(h'.row hz ln d').trans ((restrict_equiv o u₀ l w ht hn sub pr).symm.trans
    (pushforward o u₀ l w ht e' h t₂))⟩

end IU13B1.Views
