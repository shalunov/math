import IU13BPrefixForces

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
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}

variable {W' K' : V.obj}


def Ticket (V : ZFCModel.{0}) (φ : Formula)
    (P L T D o b E W f j d K i m v w : V.obj) :=
  ∃ Q S N R H, Cut V P m Q ∧ Restricted V L Q S ∧ Pool V φ Q S o b H N ∧
    Spec V Q S m N R T D ∧ V.atPair N w b ∧ Clear V Q S o E W f j d K i v N b w

theorem ticketF (φ : Formula) (P L T D o b E W f j d K i m v w : Nat) :
    Uniform (fun V s => Ticket V φ (s P) (s L) (s T) (s D) (s o) (s b) (s E) (s W)
      (s f) (s j) (s d) (s K) (s i) (s m) (s v) (s w)) := by
  unfold Ticket
  repeat first | apply cutF | apply restrictF | apply poolF | apply specF | apply clearF
               | apply SyntaxAll.entryF | apply con | apply exF

theorem ticket [Countable V.obj] (sys : System V P L T D φ ψ)
    (hm : V.mem m V.omegaTwo) (o : V.Ordinal d) (a' : V.Map f A U) (space : V.Product d A K)
    (E W j i v : V.obj) :
    ∃ w, Ticket V φ P L T D V.omega V.empty E W f j d K i m v w := by
  obtain ⟨Q,S,N,R,s,h,⟨α,H,b,c,l,_⟩,_,z⟩ := sys.cells _ hm
  have ct : Cut V P m Q := restricted_site sys.base s hm
  have e : Restricted V L Q S := by
    intro p q
    constructor
    · intro r
      obtain ⟨k,n⟩ := h.2.1 _ _ r
      exact ⟨k,n,(sys.base.2.2 _ _ ((ct _).mp k).1 ((ct _).mp n).1).mpr ((s.2.2 _ _ k n).mp r)⟩
    rintro ⟨k,n,r⟩
    exact (s.2.2 _ _ k n).mpr ((sys.base.2.2 _ _ ((ct _).mp k).1 ((ct _).mp n).1).mp r)
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn ct)) := ⟨Q,S,fun _ => Iff.rfl,e⟩
  have hp := blank_at sys.iter ct
  obtain ⟨n,raw⟩ := always_active sys hm ct hp
  obtain ⟨w,r,t⟩ := issue M sys.firstCode b c l ((z.1 _ _).mp raw).2.2 hp o a' space E W j i v
  exact ⟨w,Q,S,N,R,H,ct,e,l,z,r,t⟩

end IU13B1.Causal
