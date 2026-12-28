import IU13BPriorFreeze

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

variable {a' P' L' T' D' Q' R' X₀ Y₃ U₃ H₃ p₃ q₃ : V'.obj}
    {G' G₃ : Set V'.obj}
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a')
    (g₃ : Generic (internalOrder s₃.it.orderOn) G₃)
    (stock₃ : Stock (s₃.world g₃))
    (mt₃ : Mounted s₃ X₀ Y₃ U₃ H₃)
    (l' : Inclusion (s₀.world g) (s₃.world g₃)) (ont : Function.Surjective l'.j)
    (N : Presentation (tripleOrder stock)) (N' : Presentation (tripleOrder stock₃))
variable {G₁ : Set V.obj}


variable {φ₃ ψ₃ : Formula}
variable (sys₃ : System V' P' L' T' D' φ₃ ψ₃)
variable (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (h' : Generic (internalOrder s₃.it.orderOn) G')

def Another (s₀ : Cross.Stage V P L T D Q R a)
    (s₃ : Cross.Stage V' P' L' T' D' Q' R' a') (p : V.obj)
    (h : Generic (internalOrder s₀.it.orderOn) G₁)
    (h' : Generic (internalOrder s₃.it.orderOn) G')
    {G₂ : Set V.obj} {G₄ : Set V'.obj}
    (e : Generic (internalOrder s₀.it.orderOn) G₂)
    (e' : Generic (internalOrder s₃.it.orderOn) G₄) :=
  ∃ R₂ R₄, ∃ s₂ : Cross.Stage V P L T D R R₂ (V.succ a),
    ∃ s₄ : Cross.Stage V' P' L' T' D' R' R₄ (V'.succ a'),
      ∃ (B : Stock (s₂.world h)) (B' : Stock (s₄.world h'))
        (l : Inclusion (s₂.world h) (s₄.world h')) (L : Presentation (tripleOrder B))
        (L' : Presentation (tripleOrder B')),
        Function.Surjective l.j ∧ Coupled s₂ h B s₄ h' B' l L L' e e' ∧ Recurs s₂ s₄ p e e'

include sys sys₃ mt mt₃ ont in
theorem stride [Countable V.obj] [Countable V'.obj]
    (w : Coupled s₀ g stock s₃ g₃ stock₃ l' N N' h h') (p₁ : p ∈ G₁) :
    ∃ m, Viable V' P' (V'.succ a') (segment V' G' R') m ∧
      ∀ q, Viable V' P' (V'.succ a') (segment V' G' R') q → V'.atPair L' q m →
      ∃ G₂ G₄, ∃ e : Generic (internalOrder s₀.it.orderOn) G₂,
        ∃ e' : Generic (internalOrder s₃.it.orderOn) G₄,
          p ∈ G₂ ∧ q ∈ G₄ ∧ segment V G₁ R = segment V G₂ R ∧
          segment V' G' R' = segment V' G₄ R' ∧
          Coupled s₀ g stock s₃ g₃ stock₃ l' N N' e e' ∧ Another s₀ s₃ p h h' e e' := by
  obtain ⟨_,_,s₂,s₄,l,so,go⟩ := recurs sys s₀ g stock s₃ g₃ stock₃ l' N N' sys₃ w p₁
  obtain ⟨b⟩ := stock_exists (s₂.world h)
  obtain ⟨b'⟩ := stock_exists (s₄.world h')
  obtain ⟨L₀⟩ := triple_presentation b
  obtain ⟨L₁⟩ := triple_presentation b'
  obtain ⟨m,_,v,all⟩ := go b b' L₀ L₁
  refine ⟨m,v,?_⟩
  intro q ok below
  obtain ⟨G₄,e',eq₄,mem⟩ := Tail.through s₄ h' ok
  have mp := e'.weaker _ mem _ ⟨ok.1,v.1,below⟩
  obtain ⟨G₂,e,pe,c⟩ := all e' eq₄.symm mp
  have eq₂ : segment V G₁ R = segment V G₂ R := by
    obtain ⟨_,_,_,a₀,_⟩ := c
    exact a₀.1
  have z := freeze s₀ g stock mt s₃ g₃ stock₃ mt₃ l' ont N N' h h' w e e' eq₂ eq₄.symm
  exact ⟨G₂,G₄,e,e',pe,mem,eq₂,eq₄.symm,z,_,_,s₂,s₄,b,b',l,L₀,L₁,so,c,
    recurs sys s₂ h b s₄ h' b' l L₀ L₁ sys₃ c pe⟩

end IU13B1.Prior
