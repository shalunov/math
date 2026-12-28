import IU13BVisibleRule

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

theorem Rule.falling (q : Rule M T f F d π κ μ x e u v) (md : M.Map d F M.omega) :
    ∃ y, Falling M F d x κ y := by
  obtain ⟨i,l,a₀⟩ := slices M F d
  obtain ⟨P,j,p,h,r⟩ := demands l κ d x
  obtain ⟨y,t,g⟩ := q.2 i j _ l h (by
    intro n b
    refine ⟨a₀ n b,?_⟩
    intro z hz view
    obtain ⟨a,q₀,k⟩ := panel view
    exact q.1 _ _ _ _ _ _ b hz view q₀ (a₀ n b) p ((finite_demand (a₀ n b) md k).mp (r n b)))
  refine ⟨y,t,?_⟩
  intro u w hu hw vu vw ch
  obtain ⟨n,b,k⟩ := pair_index md hu hw
  obtain ⟨a₁,b₁⟩ := k _ (a₀ _ b)
  obtain ⟨q',mq,sub,good⟩ := g _ b
  rw [map_at t (sub _ (mq.2 _ a₁).2),map_at t (sub _ (mq.2 _ b₁).2)]
  exact ((r n b _).mp good).2 _ _ a₁ b₁ vu vw ch _ _ (mq.2 _ a₁).2 (mq.2 _ b₁).2

theorem Run.diagram (r : Run M M.omega d π x ρ) (grid : Grid M π)
    (md : M.Map d F M.omega) (inj : M.InjOn d F) (l : Label M F d x κ f) :
    Diagram M d π ρ F f := fun _ _ a b => (l.2 _ _ a b).trans (r.bit grid md inj a b).symm

theorem universal (w : words M F) (md : M.Map d F M.omega) (inj : M.InjOn d F)
    (onto : M.Onto d F M.omega) (wf : WF M F d W) (grid : Grid M π)
    (h : ∀ z, M.mem z T ↔ Shape M M.omega z False) :
    ∃ g f, M.Map g (M.power M.omega) (M.power M.omega) ∧ M.Map f T (M.power M.omega) ∧
      (∀ x, real M x → Run M M.omega d π x (M.app g x)) ∧ Aligned M T g f π ∧
      ∀ κ μ, M.Ordinal κ → Ultra M κ μ → Normal M κ μ → M.mem M.omega κ → M.sub M.omegaOne κ →
      ∀ x e u v, real M x → M.sub u e → M.sub v e →
        (M.mem x W ↔ valid M F d x ∧ Rule M T f F d π κ μ x e u v) := by
  obtain ⟨g,f,m,k,r,j⟩ := setup (shape_iff.mpr fun _ a => (h _).mp a) grid md inj onto
  refine ⟨g,f,m,k,r,j,?_⟩
  intro κ μ o ul norm wk sub x e u v hx su sv
  constructor
  · intro l
    obtain ⟨y,q⟩ := label w md inj onto wf l sub
    exact ⟨((wf _).mp l).2.1,rule_of_diagram md inj o ul norm wk h j hx su sv q.falls
      ((r _ hx).diagram grid md inj q)⟩
  rintro ⟨a,b⟩
  obtain ⟨y,l⟩ := b.falling md
  exact (wf _).mpr ⟨hx,a,l.no_branch w⟩

end IU13B1.VisibleOrder
