import IU13BCausalRefusal

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}

theorem prepare [Countable V.obj] (sys : System V P L T D φ ψ)
    (M : Presentation Ω) (A₀ : Stock V) (i : V.mem a d) (o : V.Ordinal d)
    (old : Opens Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (live : Insists Ω A₀ (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) p)
    (graph : Overlap.Recorded M A₀ U₀ ρ₀ f₀) (pair : Pairing V h) (bl : Blocks sys C' h)
    (τ : V.obj) (l₀ : List Formula)
    (shape : ∀ H A, Hull V H A l₀ → ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x) :
    ∃ Q R, Cut V P V.empty Q ∧ Cut V P (V.succ V.empty) R ∧
      Prepared M sys a d p τ h C' f₀ Q R l₀ := by
  obtain ⟨Q,c⟩ := cut_exists V P V.empty
  obtain ⟨R,k'⟩ := cut_exists V P (V.succ V.empty)
  have ord := V.laws.omegaTwo_spec
  have low : V.mem V.empty V.omegaTwo := ord.1.1.1 _ ord.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
  obtain ⟨s₀,_,_,_,_,mt⟩ := mount sys low c k'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,e,_,q,z,hz,tz,r⟩ :=
    choose_hull sys s₀ mt M i o old live τ l₀ [h,C',f₀]
  refine ⟨Q,R,c,k',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,z,
    src,e,hz,tz,shape _ _ src.main.collapse.hull,?_⟩
  intro k J sub hk cut
  obtain ⟨mq,srv⟩ := r _ _ sub hk cut
  exact ⟨mq,fun _ _ ml l₁ => reject_at sys s₀ mt graph pair bl src o hk (sub _ tz) cut mq srv ml l₁⟩

end IU13B1.Causal
