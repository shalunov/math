import IU13BVisibleFirst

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

theorem longer (ms : M.Map s n M.omega) (mt : M.Map t m M.omega)
    (hn : M.mem n M.omega) (hm : M.mem m M.omega) (u : M.sub s t) (neq : t ≠ s) : M.mem n m := by
  by_contra no
  have a : M.sub m n := (ord_compare (ord_mem M.omega_ord hn) (ord_mem M.omega_ord hm)).resolve_right no
  apply neq
  apply M.laws.ext
  intro z
  refine ⟨?_,u z⟩
  intro i
  obtain ⟨j,r,rfl⟩ := mt.1 _ i
  have h := (ms.2 _ (a _ r)).2
  exact (map_at mt (u _ h)).symm ▸ h

theorem first_agree (ms : M.Map s n M.omega) (u : M.sub s t) (v : M.sub s w) (j : M.mem i n) :
    ∃ a, M.atPair t i a ∧ M.atPair w i a :=
  ⟨_,u _ (ms.2 _ j).2,v _ (ms.2 _ j).2⟩

theorem child_first (c : child M M.omega s t) : Before M M.omega t s := by
  obtain ⟨n,_,hn,rfl,ms,mt,h⟩ := c
  refine ⟨n,hn,fun _ i => first_agree ms h (fun _ l => l) i,
    _,(mt.2 _ ((M.mem_succ n n).mpr (.inr rfl))).2,?_⟩
  exact fun _ a => (not_self M _ (pair_domain ms a).1).elim

theorem cannot_skip (ms : M.Map s n M.omega) (mt : M.Map t m M.omega)
    (mw : M.Map w k M.omega) (u : M.sub s t) (v : M.sub s w) (hn : M.mem n M.omega)
    (a₀ : M.atPair t n a) (z : Before M M.omega w t) :
    ∃ b, M.atPair w n b ∧ (b = a ∨ M.mem b a) := by
  obtain ⟨i,hi,h,b,y,l⟩ := z
  rcases M.omega_ord.2.2 i n hi hn with rfl|e|e
  · exact ⟨_,y,.inr (l _ a₀)⟩
  · obtain ⟨d,r,q⟩ := first_agree ms u v e
    have eq := pair_eq mw q y
    obtain rfl := eq
    exact (not_self M _ (l _ r)).elim
  obtain ⟨c,r,q⟩ := h n e
  exact ⟨c,r,.inl (pair_eq mt q a₀)⟩

end IU13B1.VisibleOrder
