import IU13BPriorRealPair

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

open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (stock : Stock (s₀.world g))
variable {Y₀ A₂ h₂ p₂ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (dd : V.mem d V.omegaTwo) (ai : V.mem a d)
  (car : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (mt : Mounted s₀ X Y U H)
variable {P₂ L₂ T₂ D₂ f₂ : (s₀.world g).obj} {φ' ψ' : Formula}


variable {Z₂ : Set (s₀.world g).obj}
  (z₂ : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) car)) Z₂)

variable {Z' : Set (s₀.world g).obj} (z' : Generic (tripleOrder stock) Z')
variable {V₀ ρ₀ : (s₀.world g).obj}
  (cv : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (lk : Link s₀ g stock V₀ ρ₀)

variable {G₁ : Set V.obj} (h : Generic (internalOrder s₀.it.orderOn) G₁)
  (N : Presentation (tripleOrder stock))
variable {Q₂ R₂ X₃ Y₃ U₃ H₃ : (s₀.world g).obj}
    (sys₂ : System (s₀.world g) P₂ L₂ T₂ D₂ φ' ψ')
    (s₃ : Cross.Stage (s₀.world g) P₂ L₂ T₂ D₂ Q₂ R₂ (s₀.world g).empty)
    (mt₃ : Mounted s₃ X₃ Y₃ U₃ H₃)
    {G₃ G₄ : Set (s₀.world g).obj}
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃)) (N₃ : Presentation (tripleOrder stock₃))
    (h₃ : Generic (internalOrder s₃.it.orderOn) G₄)

variable {R₅ X₅ Y₅ U₅ H₅ : V.obj} {R₆ X₆ Y₆ U₆ H₆ m₃ m₄ μ₃ : (s₀.world g).obj}
    (s₅ : Cross.Stage V P L T D R R₅ (V.succ a)) (mt₅ : Mounted s₅ X₅ Y₅ U₅ H₅)
    (s₆ : Cross.Stage (s₀.world g) P₂ L₂ T₂ D₂ R₂ R₆ ((s₀.world g).succ (s₀.world g).empty))
    (mt₆ : Mounted s₆ X₆ Y₆ U₆ H₆)



variable (gr : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) car))
    ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
    ((checkInclusion s₀.site (s₀.before g)).j R) f₂)

def Advance (p : V.obj) (p₂ μ₃ f₂ : (s₀.world g).obj)
    (h₃ : Generic (internalOrder s₃.it.orderOn) G₄) :=
  let M := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn k₀) car)
  ∃ G₂, ∃ y : Generic (internalOrder s₀.it.orderOn) G₂,
    ∃ z : Generic (internalOrder (tail_order e (cut_order s₀.it.orderOn k₀) car))
      (projected e (segment V G₂ J)),
    e.j p = p₂ ∧ p₂ ∈ projected e (segment V G₂ J) ∧ segment V G Q = segment V G₂ Q ∧
    Coupled s₀ g stock s₃ g₃ stock₃ (checkInclusion s₃.site (s₃.before g₃)) N N₃ y h₃ ∧
    (∀ x, V.mem x R → (x ∈ G₂ ↔
      (s₃.after h₃).mem (check (nextSite s₃) (s₃.after h₃) (e.j x)) ((s₃.after h₃).name μ₃))) ∧
    (∃ D : Stock (s₆.world h₃), ∀ x, V.mem x R₅ → (x ∈ G₂ ↔
      ∃ t, (s₃.after h₃).mem (check (nextSite s₃) (s₃.after h₃) (e.j t)) ((s₃.after h₃).name μ₃) ∧
      Bank13B2.Prefix V x (V.succ a) t ∧ ∀ u, V.atPair x (V.succ a) u →
        (s₆.before h₃).name (translated (nextSite s₃) μ₃ (e.j u)) ∈ s₆.active h₃ D)) ∧
    Recurs s₅ s₆ p y h₃ ∧
    (∀ x y, real M x → real M y →
      ((extension B z).atPair (z.name f₂) (check B z x) (check B z y) ↔
        ∃ q ∈ G₄, Mark M Q₂ R₂ q (M.ordered x y)))

end IU13B1.Prior
