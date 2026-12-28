import IU13BPriorLowerTrace

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h f' : V.obj}

def EarlyCode (M : Presentation Ω) (z : Generic Ω Z) (τ X : V.obj) :=
  ∃ F, Visible (checkInclusion M z) F (segment V Z X) ∧
    ∃ σ, interpret (extension M z) F ((checkInclusion M z).j σ) = z.name τ

theorem restriction (N : Presentation Ω') (z : Generic Ω Z) (g : Generic Ω' G)
    (cut : G = segment V Z X)
    (small : EarlyCode M z τ X)
    (pair : Pairing V h) (ev : Evaluator M h V.empty (V.succ V.one) V.empty U)
    (rel : Reliable M h p τ) (tr : Short.Trace M A f U τ p) (pz : p ∈ Z)
    (gr : GraphName M a I R f) (gr' : GraphName N a I R f') :
    ∃ U' q σ, Evaluator N h V.empty (V.succ V.one) V.empty U' ∧ q ∈ G ∧
      Reliable N h q σ ∧ Short.Trace N A f' U' σ q := by
  obtain ⟨F,v,σ,s⟩ := small
  rw [←cut] at v
  obtain ⟨j,t,b,_⟩ := embed_extension N g v
  have bit (x y) (hx : real V x) (hy : real V y)
      (u : (extension N g).atPair (g.name f') (check N g x) (check N g y)) :
      (extension M z).atPair (z.name f) (check M z x) (check M z y) := by
    obtain ⟨r,hg,slot⟩ := (gr' g x y hx hy).mp u
    rw [cut] at hg
    exact (gr z _ _ hx hy).mpr ⟨_,hg.1,slot⟩
  obtain ⟨U',q,e,m,l,a⟩ := lower_trace z g j b ((t σ).trans s) pair ev rel tr pz bit
  exact ⟨U',q,σ,e,m,l,a⟩

theorem projection_cut (base : Inclusion V V') (sub : V.sub Q J) :
    projected base (segment V G Q) = segment V' (projected base (segment V G J)) (base.j Q) := by
  ext x
  constructor
  · rintro ⟨p,⟨m,i⟩,rfl⟩
    exact ⟨⟨_,⟨m,sub _ i⟩,rfl⟩,(base.mem _ _).mpr i⟩
  rintro ⟨⟨p,⟨m,_⟩,rfl⟩,i⟩
  exact ⟨_,⟨m,(base.mem _ _).mp i⟩,rfl⟩

end IU13B1.Prior
