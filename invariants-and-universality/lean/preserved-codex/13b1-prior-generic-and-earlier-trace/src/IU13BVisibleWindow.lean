import IU13BVisibleBoard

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

theorem Run.same (c : Run M M.omega d π x ρ) (b : Run M M.omega d π y σ)
    (grid : Grid M π) (md : M.Map d F M.omega) (inj : M.InjOn d F) (onto : M.Onto d F M.omega)
    (hn : M.mem n M.omega) (l : ∀ j, M.mem j n → (M.mem j x ↔ M.mem j y))
    (hi : M.mem i n) (hj : M.mem j n) :
    Bit M π ρ i j ↔ Bit M π σ i j := by
  obtain ⟨s,a,rfl⟩ := onto _ (M.omega_ord.1 _ hn _ hi)
  obtain ⟨t,h,rfl⟩ := onto _ (M.omega_ord.1 _ hn _ hj)
  rw [c.bit grid md inj a h,b.bit grid md inj a h]
  unfold Earlier
  rw [restrict_present md a ⟨_,(md.2 _ a).2,hi⟩ l,restrict_present md h ⟨_,(md.2 _ h).2,hj⟩ l]

def Aligned (M : ZFCModel.{0}) (T g f π : M.obj) :=
  ∀ x e u v i n z, real M x → M.mem n M.omega → M.mem z T → View M i n x e u v z →
    ∀ a b, M.mem a n → M.mem b n → (Bit M π (M.app g x) a b ↔ Bit M π (M.app f z) a b)

theorem setup {later : Prop} (t : token M M.omega T later)
    (grid : Grid M π) (md : M.Map d F M.omega) (inj : M.InjOn d F) (onto : M.Onto d F M.omega) :
    ∃ g f, M.Map g (M.power M.omega) (M.power M.omega) ∧ M.Map f T (M.power M.omega) ∧
      (∀ x, real M x → Run M M.omega d π x (M.app g x)) ∧ Aligned M T g f π := by
  obtain ⟨g,m,j⟩ := program M d π
  obtain ⟨f,k,h⟩ := board t m
  refine ⟨g,f,m,k,j,?_⟩
  intro x e u v i n z hx hn hz view a b ha hb
  obtain ⟨y,w,s⟩ := panel view
  obtain ⟨hy,eq⟩ := h _ hz _ w
  rw [eq]
  exact (j _ hx).same (j _ hy) grid md inj onto hn s ha hb

theorem Aligned.row (k : Aligned M T g f π) (hx : real M x) (hn : M.mem n M.omega)
    (hz : M.mem z T) (v₀ : View M i n x e u v z) (q : Slice M F d n A) (m : M.Map d F M.omega) :
    Row M κ μ d π (M.app g x) A R ↔ Row M κ μ d π (M.app f z) A R :=
  finite_row q m (k _ _ _ _ _ _ _ hx hn hz v₀)

end IU13B1.VisibleOrder
