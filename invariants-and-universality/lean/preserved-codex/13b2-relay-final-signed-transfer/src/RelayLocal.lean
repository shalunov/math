import RelayCriteria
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

def locallySame (M : Presentation O) (G : Set V.obj) (x y : V.obj) :=
  ∃ t ∈ G, Bisim V M.edges t x y

def locallyFound (M : Presentation O) (G : Set V.obj) (x y : V.obj) :=
  ∃ t ∈ G, Seek V M.edges t x y

def localChild (V : ZFCModel.{0}) (G : Set V.obj) (x a : V.obj) :=
  ∃ t ∈ G, V.atPair x a t

theorem NameSlice.visit (h : NameSlice M H A U f forms G)
    {J : Ter V} (r : SomeCuts V M.carrier M.edges J A) (m : V.mem x A) (n : V.mem y A)
    (k : ∀ {t}, O.valid t → ∃ q, Refines O q t ∧ J M.edges q x y) :
    ∃ t ∈ G, J M.edges t x y := by
  obtain ⟨B,b,d⟩ := r x y m n
  have dense : DenseOn V M.carrier M.edges B := by
    refine ⟨fun _ z => ((d _).mp z).1,?_⟩
    intro p w
    obtain ⟨q,l,y⟩ := k ((M.valid _).mp w)
    exact ⟨_,(d _).mpr ⟨(M.valid _).mpr l.1,y⟩,(M.edge _ _).mpr l⟩
  obtain ⟨_,u,_,v⟩ := h.gen.meets _ b dense
  exact ⟨_,u,((d _).mp v).2⟩

theorem NameSlice.refine (h : NameSlice M H A U f forms G) (i : p ∈ G) (j : q ∈ G) :
    ∃ t ∈ G, Refines O t p ∧ Refines O t q := by
  obtain ⟨_,w,a,b⟩ := h.gen.directed _ i _ j
  exact ⟨_,w,(M.edge _ _).mp a,(M.edge _ _).mp b⟩

theorem NameSlice.larger (h : NameSlice M H A U f forms G) (i : p ∈ G) (j : V.mem q A)
    (u : V.atPair M.edges p q) : q ∈ G :=
  h.gen.weak _ i _ j ((M.valid _).mpr ((M.edge _ _).mp u).2.1) u

theorem NameSlice.good (h : NameSlice M H A U f forms G) (i : p ∈ G) : O.valid p :=
  (M.valid _).mp (h.gen.inside _ i).2

theorem NameSlice.found (h : NameSlice M H A U f forms G)
    (m : V.mem x A) (n : V.mem y A) :
    locallyFound M G x y ↔
      ∃ b, V.mem b A ∧ localChild V G y b ∧ locallySame M G x b := by
  constructor
  · rintro ⟨t,l,_,b,r,rfl,i₀,w,i₁⟩
    have a := h.sub _ (h.c.hull.inside _ n) _ w
    obtain ⟨_,e,_,_,rfl,j,z,k⟩ := h.cuts.offer h.c.hull.pairs t x y
      (h.gen.inside _ l).1 m n ⟨_,a,b,r,rfl,i₀,w,i₁⟩
    obtain ⟨u,v⟩ := h.c.unpack e
    exact ⟨_,u,⟨_,h.larger l v j,z⟩,_,l,k⟩
  rintro ⟨b,_,⟨q,r,w⟩,t,l,k⟩
  obtain ⟨u,e,a,c⟩ := h.refine r l
  exact ⟨_,e,_,b,q,rfl,(M.edge _ _).mpr a,w,lower M k c⟩

end IU13B2.Dyadic.InternalTree.Loom
