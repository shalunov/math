import IU13BVisibleBad

namespace IU13B1.VisibleOrder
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

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

theorem next_bad (w : words M F) (b₀ : M.sub B F) (hs : M.mem s F)
    (h : Bad M M.omega B s) :
    ∃ v, M.mem v F ∧ child M M.omega s v ∧ Bad M M.omega B v := by
  obtain ⟨n,hn,ms⟩ := (w _).mp hs
  obtain ⟨t,a,ht,k,d₀,mi⟩ := least_digit w b₀ hn ms h
  obtain ⟨m,hm,mt⟩ := (w _).mp (b₀ _ ht)
  have self := (M.mem_succ n n).mpr (.inr rfl)
  obtain ⟨v,mv,y⟩ := Wadge.restrict_map mt (sub_succ (ord_mem M.omega_ord hm) (pair_domain mt d₀).1)
  have z : M.sub s v := by
    intro l g
    obtain ⟨i,hi,rfl⟩ := ms.1 _ g
    have j := (mv.2 i ((M.mem_succ _ _).mpr (.inl hi))).2
    exact pair_eq mt (y _ j) (k _ g) ▸ j
  have a₀ : M.atPair v n a := by
    have j := (mv.2 _ self).2
    exact pair_eq mt (y _ j) d₀ ▸ j
  refine ⟨v,(w _).mpr ⟨_,M.laws.infinity.1.2 _ hn,mv⟩,⟨n,_,hn,rfl,ms,mv,z⟩,⟨_,ht,y⟩,?_⟩
  intro r hr b
  obtain ⟨u,hu,hu',o⟩ := h.2 _ hr (fun _ l => b _ (z _ l))
  obtain ⟨_,_,mr⟩ := (w _).mp (b₀ _ hr)
  obtain ⟨_,_,mu⟩ := (w _).mp (b₀ _ hu)
  obtain ⟨i,hit,l⟩ := cannot_skip ms mr mu (fun _ l => b _ (z _ l)) hu' hn (b _ a₀) o
  obtain rfl := l.resolve_right (mi _ _ hu hu' hit)
  refine ⟨_,hu,?_,o⟩
  intro g j
  obtain ⟨i,e,rfl⟩ := mv.1 _ j
  rcases (M.mem_succ _ _).mp e with e|rfl
  · have f₀ := (ms.2 _ e).2
    exact pair_eq mv (z _ f₀) j ▸ hu' _ f₀
  exact pair_eq mv a₀ j ▸ hit

end IU13B1.VisibleOrder
