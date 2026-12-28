import IU13BVisibleCollapse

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

def Label (M : ZFCModel.{0}) (A d x κ f : M.obj) :=
  M.Map f A κ ∧ ∀ s t, M.mem s A → M.mem t A →
    (M.mem (M.app f s) (M.app f t) ↔ Earlier M M.omega d x s t)

theorem Label.falls (h : Label M F d x κ f) : Falling M F d x κ f :=
  ⟨h.1,fun _ _ a b j l c => (h.2 _ _ b a).mpr (.inl ⟨l,j,child_first c⟩)⟩

theorem label (w : words M F) (md : M.Map d F M.omega) (inj : M.InjOn d F)
    (onto : M.Onto d F M.omega) (wf : WF M F d W) (hx : M.mem x W) (sub : M.sub M.omegaOne κ) :
    ∃ g, Label M F d x κ g := by
  obtain ⟨f,fall⟩ := Projection.ordinals w md inj wf hx
  obtain ⟨R,c⟩ := code md inj x
  obtain ⟨p,T,h,k,r⟩ := (founded w md inj onto ((wf _).mp hx).2.1 fall c).number
  obtain ⟨g,q,e⟩ := Towers.compose md h
  refine ⟨g,⟨q.1,fun i b => ⟨sub _ (M.laws.omegaOne_spec.1.1.1 _ k _ (q.2 _ b).1),(q.2 _ b).2⟩⟩,?_⟩
  intro s t hs ht
  rw [e.equal md h q hs,e.equal md h q ht,r _ _ (md.2 _ hs).1 (md.2 _ ht).1,c _ _ hs ht]

theorem restrict_present (md : M.Map d F M.omega) (_hs : M.mem s F)
    (a : ∃ i, M.atPair d s i ∧ M.mem i n)
    (l : ∀ i, M.mem i n → (M.mem i x ↔ M.mem i y)) :
    present M d x s ↔ present M d y s := by
  obtain ⟨i,t,h⟩ := a
  constructor
  · rintro ⟨j,u,k⟩
    obtain rfl := pair_eq md t u
    exact ⟨_,u,(l _ h).mp k⟩
  rintro ⟨j,u,k⟩
  obtain rfl := pair_eq md t u
  exact ⟨_,u,(l _ h).mpr k⟩

end IU13B1.VisibleOrder
