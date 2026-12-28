import IU13BVisibleWindow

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

def Rule (M : ZFCModel.{0}) (T f F d π κ μ x e u v : M.obj) :=
  (∀ n z a A P R, M.mem n M.omega → M.mem z T → View M n n x e u v z → Panel M z a →
    Slice M F d n A → M.Product F κ P → Demand M M.omega (M.power P) A d a R →
      Row M κ μ d π (M.app f z) A R) ∧
  (∀ i j Y, M.Map i M.omega (M.power F) → M.Map j M.omega Y →
    (∀ n, M.mem n M.omega → Slice M F d n (M.app i n) ∧
      ∀ z, M.mem z T → View M n n x e u v z →
        Row M κ μ d π (M.app f z) (M.app i n) (M.app j n)) →
    ∃ g, M.Map g F κ ∧ ∀ n, M.mem n M.omega →
      ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n))

theorem screen (h : ∀ z, M.mem z T ↔ Shape M M.omega z False)
    (su : M.sub u e) (sv : M.sub v e) (hn : M.mem n M.omega) (x : M.obj) :
    ∃ z, M.mem z T ∧ View M n n x e u v z := by
  obtain ⟨z,l⟩ := view_exists hn hn x e u v
  exact ⟨z,(h _).mpr (view_shape l hn (.inr ⟨id,rfl⟩) su sv),l⟩

theorem rule_of_diagram (md : M.Map d F M.omega) (inj : M.InjOn d F)
    (o : M.Ordinal κ) (ul : Ultra M κ μ) (norm : Normal M κ μ) (wk : M.mem M.omega κ)
    (h : ∀ z, M.mem z T ↔ Shape M M.omega z False)
    (k : Aligned M T g f π) (hx : real M x) (su : M.sub u e) (sv : M.sub v e)
    (l : Falling M F d x κ y) (r : Diagram M d π (M.app g x) F y) :
    Rule M T f F d π κ μ x e u v := by
  constructor
  · intro n z a A P R hn hz view p s b q
    obtain ⟨a',p',s'⟩ := panel view
    obtain rfl := p.eq p'
    exact (k.row hx hn hz view s md).mp (accepts ul l r n hn _ s _ _ b
      ((finite_demand s md s').mpr q))
  intro i j Y mi mj rows
  apply stable o ul norm wk l.1 r _ _ _ mi mj
  intro n hn
  obtain ⟨z,hz,v'⟩ := screen h su sv hn x
  obtain ⟨a,t⟩ := rows n hn
  exact ⟨Towers.bound a md inj,(k.row hx hn hz v' a md).mpr (t _ hz v')⟩

end IU13B1.VisibleOrder
