import IU13BViewsPath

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


structure Fan (M : ZFCModel.{0}) (F d π κ μ B S L T D η y ρ i ν f : M.obj) : Prop where
  code : real M ρ
  fits : Fits M F d ρ y B L
  seq : Sequence M F d π ρ κ μ B S i ν
  labels : M.Map f F κ
  describes : Diagram M d π ρ F f
  realize : Rich M F κ μ B i ν f
  at_view : ∀ n z, M.mem n M.omega → M.mem z T → Length M z n →
    ReadsRow M κ D η z n (M.app i n) B (M.app ν n)

def Supported (M : ZFCModel.{0}) (F d π κ μ B S L T D η y : M.obj) :=
  ∃ ρ i ν f, Fan M F d π κ μ B S L T D η y ρ i ν f

theorem Bundle.equiv (h' : Bundle M κ μ T P D η)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w : M.mem M.omega κ)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (idx : Index M F d π κ μ B L)
    (prod : M.Product M.omega (M.power B) Z) (bd : Ceiling M Z β) (y : M.obj) :
    Towers.Scan M F d π κ μ B S L Z β y ↔ Supported M F d π κ μ B S L T D η y := by
  constructor
  · rintro ⟨ρ,i,ν,r',t',a',no⟩
    have valid := idx.accept r' t'
    have d' := mt (bounded_drop bd a' idx.1 prod).mp no
    obtain ⟨f,mf,df⟩ := realize_diagram a' m₀ idx.1 o u₀ valid prod d'
    exact ⟨ρ,i,ν,f,r',t',a',mf,df,abundant o u₀ l w mf df a' m₀ di,
      fun _ _ hn hz ln => h'.recovers o u₀ l w a' valid m₀ di hn hz ln⟩
  rintro ⟨ρ,i,ν,f,k'⟩
  have no := no_drop k'.seq idx.1 prod (k'.realize.thread o u₀ k'.labels)
  exact ⟨ρ,i,ν,k'.code,k'.fits,k'.seq,mt (bounded_drop bd k'.seq idx.1 prod).mpr no⟩

def Request (M : ZFCModel.{0}) (B ν j : M.obj) :=
  M.Map j M.omega (M.power (M.power B)) ∧ ∀ n, M.mem n M.omega → M.mem (M.app j n) (M.app ν n)

def Handled (M : ZFCModel.{0}) (F d π κ ρ i j a f : M.obj) :=
  ∃ g, Satisfies M F κ i j g ∧ Change M a f g ∧ Diagram M d π ρ F g

theorem Fan.handle (o : M.Ordinal κ) (u₀ : Ultra M κ μ)
    (c : Fan M F d π κ μ B S L T D η y ρ i ν f) (r' : Request M B ν j) :
    ∃ X, M.mem X μ ∧ ∀ a, Rising M a κ X → Handled M F d π κ ρ i j a f := by
  obtain ⟨X,hX,p'⟩ := c.realize _ r'.1 r'.2
  refine ⟨X,hX,?_⟩
  intro a ra
  obtain ⟨g,mg,j'⟩ := compose c.labels (widen ra.1 (u₀.sets _ hX))
  exact ⟨g,p' _ _ ra mg j',j',c.describes.rising o c.labels ra mg j'⟩

end IU13B1.Views
