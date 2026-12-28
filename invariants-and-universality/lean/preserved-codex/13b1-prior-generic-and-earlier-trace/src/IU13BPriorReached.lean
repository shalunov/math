import IU13BPriorSecond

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


variable (hd : Direct s₀ g stock N s₃ g₃ stock₃ N₃ p m₃)
    (cash : Cache s₀ g stock N s₃ μ₃)

def Reached (p : V.obj) (h₃ : Generic (internalOrder s₃.it.orderOn) G₄) :=
  let l := checkInclusion s₃.site (s₃.before g₃)
  ∃ G₁ G₂, ∃ h : Generic (internalOrder s₀.it.orderOn) G₁,
    ∃ e : Generic (internalOrder s₀.it.orderOn) G₂, p ∈ G₁ ∧ p ∈ G₂ ∧
      segment V G₁ R = segment V G₂ R ∧ segment V G Q = segment V G₂ Q ∧
      Coupled s₀ g stock s₃ g₃ stock₃ l N N₃ h h₃ ∧ Coupled s₀ g stock s₃ g₃ stock₃ l N N₃ e h₃ ∧
      Another s₀ s₃ p h h₃ e h₃

include sys sys₂ mt mt₃ hd cash mt₅ mt₆ in
theorem reached [Countable V.obj] (cm : (s₀.world g).mem m₃ R₂) :
    ∃ m₄, (s₀.world g).mem m₄ R₆ ∧ (s₀.world g).atPair L₂ m₄ m₃ ∧
      ActiveTwo s₀ g s₃ s₆ p μ₃ m₄ ∧
      ∀ {G₄}, ∀ h₃ : Generic (internalOrder s₃.it.orderOn) G₄, m₄ ∈ G₄ →
        Reached s₀ g stock N s₃ g₃ stock₃ N₃ p h₃ := by
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨m₄,k,le,ac⟩ := second s₀ g stock N s₃ g₃ stock₃ N₃ s₅ mt₅ s₆ mt₆ hd cash cm
  refine ⟨m₄,k,le,ac,?_⟩
  intro G' h₃ m
  have m₁ := h₃.weaker _ m _ ⟨h₃.valid _ m,((s₃.right _).mp cm).1,le⟩
  obtain ⟨G₁,h,ph,cp⟩ := hd h₃ m₁
  obtain ⟨k,ok,_,_,eq⟩ := cash g₃ stock₃ N₃ h h₃ cp
  obtain ⟨B⟩ := stock_exists (s₅.world h)
  obtain ⟨B'⟩ := stock_exists (s₆.world h₃)
  obtain ⟨L₀⟩ := triple_presentation B
  obtain ⟨L₁⟩ := triple_presentation B'
  have v := Tail.inside s₅.it.orderOn s₅.it.projections s₅.here s₅.left h rfl _ ph
  obtain ⟨G₂,e,pe,cp₂⟩ := pursue sys s₅ h B mt₅ s₆ h₃ B' mt₆ k ok L₀ L₁ v
    (fun u t => (eq u).symm ▸ ac h₃ m B' u t)
  have seg : segment V G₁ R = segment V G₂ R := by
    obtain ⟨_,_,_,i,_⟩ := cp₂
    exact i.1
  have cp₁ := freeze s₀ g stock mt s₃ g₃ stock₃ mt₃ _ (root_name s₃ g₃).2 N N₃ h h₃ cp e h₃ seg rfl
  have old : segment V G Q = segment V G₂ Q := by
    obtain ⟨_,_,_,i,_⟩ := cp₁
    exact i.1
  exact ⟨G₁,G₂,h,e,ph,pe,seg,old,cp,cp₁,_,_,s₅,s₆,B,B',k,L₀,L₁,ok,cp₂,
    recurs sys s₅ h B s₆ h₃ B' k L₀ L₁ sys₂ cp₂ pe⟩

end IU13B1.Prior
