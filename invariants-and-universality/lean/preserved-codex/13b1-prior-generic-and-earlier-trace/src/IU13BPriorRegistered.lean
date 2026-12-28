import IU13BPriorLedger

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

variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

def Paired (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ)
    (I a d p₀ τ h C' f₀ Q' R' roster : V.obj) (ls : List Formula) :=
  ∃ p c H A U f b π s r v X Y Z₀ W t j K j₀ β,
    Refines Ω p p₀ ∧ Refines Ω c p ∧
    Source M a d p τ H A U f b π s r v X Y Z₀ W t j (Causal.missed :: Supports.forms ls) ∧
    Rise.Ready V P' L' A ∧ V.mem I A ∧ Locked V M.carrier I A f a ∧
    Reading.Master V M.carrier M.edges A c ∧
    Faithful M A W f d K j₀ β b π v τ c ∧
    (∃ I', ∀ {G}, ∀ g : Generic Ω G, c ∈ G → CandidateAt M A U f p roster I' g) ∧
    Persistent M sys I a d A U f b π v W j t ∧
    ∀ k J, V.sub t k → ∀ hk : V.mem k V.omegaOne, ∀ cut : Cut V P' k J,
      ∀ l B, V.Map l V.omega B →
        OverCone M sys cut (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk)
          h C' f₀ Q' R' a d A U f b π v W j p t l c

theorem registered [Countable V.obj] (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ)
    (rule : EntryRule M) (ml : V.Map l V.omega B)
    (prop : Rich M) (hp : V.mem p₀ M.carrier) (τ I : V.obj)
    (i : V.mem a d) (o : V.Ordinal d) (ls : List Formula)
    (shape : ∀ H A, Hull V H A (Causal.missed :: Supports.forms ls) →
      ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
    (vd : ∀ {G}, ∀ z : Generic Ω G, Verdict M z a) :
    ∃ p c H A U f b π s r v X Y Z₀ W t j K j₀ β,
      Refines Ω p p₀ ∧ Refines Ω c p ∧
      Source M a d p τ H A U f b π s r v X Y Z₀ W t j (Causal.missed :: Supports.forms ls) ∧
      Rise.Ready V P' L' A ∧ V.mem I A ∧ Locked V M.carrier I A f a ∧
      Reading.Master V M.carrier M.edges A c ∧
      Faithful M A W f d K j₀ β b π v τ c ∧
      (∃ I', ∀ {G}, ∀ g : Generic Ω G, c ∈ G → CandidateAt M A U f p l I' g) := by
  let roster := l
  obtain ⟨z,rs⟩ := Supports.resolve V M.carrier M.edges
  obtain ⟨p,l,u,le,acc⟩ := access M d ((M.valid _).mp hp)
  obtain ⟨T,R,v₀,b₀,be⟩ := baseData V M.carrier I
  obtain ⟨H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,c,src,rdy,k,cp,mc⟩ :=
    simultaneous sys M prop ((M.valid _).mpr le.1) τ i o (Causal.missed :: Supports.forms ls) [l,u,z,V.power M.carrier,roster,I,T,R,v₀,b₀]
  obtain ⟨_,_,hi⟩ := src.high
  have lock := locked (a := a) src.main.collapse hi.transitive be (fun x h => k x (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ h))))))
  have loc := shape H A src.main.collapse.hull
  obtain ⟨K,j₀,β,x⟩ := authentic loc src o acc (k l (by simp)) (k u (by simp)) cp mc vd
  exact ⟨p,c,H,A,U,f,b,π,s,r,v,X,Y,Z₀,W,t,j,K,j₀,β,le,cp,src,rdy,k I (by simp),lock,mc,x,
    ledger rule ml (k roster (by simp)) src (k _ (by simp)) rs (k _ (by simp)) mc cp⟩


end IU13B1.Prior
