import IU13BPriorOpening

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
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

variable {N₁ : ZFCModel.{0}}
variable (z : Generic Ω Z) (g : Generic Ω' G)
variable (l : Inclusion (extension M z) N₁) (e : Inclusion (extension B₀ g) N₁)
variable (co : ∀ x, e.j ((checkInclusion B₀ g).j x) = (compose (checkInclusion M z) l).j x)

include w₀ tr nxt in
theorem misread (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (hit : Hits V M.carrier M.edges A Z) (sa : V.mem S A₁) (ta : V.mem T A₁)
    (h' : Hits V B₀.carrier B₀.edges A₁ G)
    (m : V.mem n V.omega)
    (ne : ¬(z.mem (check M z n) (z.name τ) ↔
      Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T) n)) :
    ¬ Fit M B₀ g A W β d Z := by
  intro fit
  have valid (q) (mp : V.mem q M.carrier) (ma : V.mem q A) :=
    fit q mp ma (fun i ⟨u,r⟩ => ((shape q mp ma).location _ _ r).1)
  have full : Rows B₀ g M.carrier A W β = Reading.Trace V A Z := by
    ext q
    constructor
    · exact fun q' => ⟨q'.1,(valid _ q'.2.1 q'.1).mp q'⟩
    exact fun q' => (valid _ ((M.valid _).mpr (z.valid _ q'.2)) q'.1).mpr q'.2
  have v := collapse_read w₀ tr g z hit full n m
  exact ne (v.symm.trans ((Causal.through w₀ tr nxt sa ta g h').2 n m))

end IU13B1.Prior
