import RelayInternalBallots
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def atVote (M : Presentation O) (G : Set V.obj) (s : Nat → V.obj) (φ : Formula) :=
  ∃ p ∈ G, Interpret V M.edges s φ p

theorem lower_vote (M : Presentation O) (l : Refines O q p)
    (h : Interpret V M.edges r₀ φ p) : Interpret V M.edges r₀ φ q :=
  (interpret_iff M _ _ l.1).mpr (monotone O _ _ ((interpret_iff M _ _ l.2.1).mp h) l)

structure Elector (M : Presentation O) (A : V.obj) (G : Set V.obj) : Prop where
  localF : LocalFilter V M.carrier M.edges A G
  hasP : V.mem M.carrier A
  hasL : V.mem M.edges A

theorem Elector.hit (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    {J : Bid V} (a : askCut V J A)
    (k : ∀ p, O.valid p → ∃ q, Refines O q p ∧ J M.edges r₀ q) :
    ∃ p ∈ G, J M.edges r₀ p := by
  obtain ⟨D,d,c⟩ := a _ _ _ h.hasP h.hasL s
  have l : DenseOn V M.carrier M.edges D := by
    refine ⟨fun _ i => ((c _).mp i).1,?_⟩
    intro p v
    obtain ⟨q,b,u⟩ := k _ ((M.valid _).mp v)
    exact ⟨_,(c _).mpr ⟨(M.valid _).mpr b.1,u⟩,(M.edge _ _).mpr b⟩
  obtain ⟨p,v,_,i⟩ := h.localF.meets _ d l
  exact ⟨p,v,((c _).mp i).2⟩

theorem Elector.decide (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    (a : askCut V (choosable V φ) A) :
    ∃ p ∈ G, choosable V φ M.edges r₀ p := by
  apply h.hit s a
  intro p v
  by_cases i : ∃ q, V.atPair M.edges q p ∧ Interpret V M.edges r₀ φ q
  · obtain ⟨q,l,b⟩ := i
    exact ⟨_,(M.edge _ _).mp l,.inl b⟩
  exact ⟨_,self v,.inr (fun q l u => i ⟨q,l,u⟩)⟩

theorem Elector.below (h : Elector M A G) (s : ∀ i, V.mem (r₀ i) A)
    (a : askCut V (choosable V φ) A) (i : p ∈ G)
    (d : ∀ q, V.atPair M.edges q p → ∃ z, V.atPair M.edges z q ∧ Interpret V M.edges r₀ φ z) :
    atVote M G r₀ φ := by
  obtain ⟨q,k,e|e⟩ := h.decide s a
  · exact ⟨_,k,e⟩
  obtain ⟨r,_,t,b⟩ := h.localF.directed _ i _ k
  obtain ⟨u,l,z⟩ := d _ t
  exact (e _ ((M.edge _ _).mpr (((M.edge _ _).mp l).trans ((M.edge _ _).mp b))) z).elim

end IU13B2.Dyadic.InternalTree.Loom
