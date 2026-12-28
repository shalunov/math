import RelaySeparateSigma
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

def endlessAt (V : ZFCModel.{0}) (o π f i x : V.obj) :=
  ∃ t S, V.atPair f x t ∧ V.sub S o ∧ V.mem i S ∧
    ∀ j, V.mem j S → ∃ k, V.mem k S ∧ Bit V π t j k

def pointed (V : ZFCModel.{0}) (o π f i U : V.obj) :=
  V.mem i o ∧ ∀ x, V.mem x U → endlessAt V o π f i x

theorem endlessAt.exists_iff (m : V.Map f (C V) (C V)) (b : V.mem x (C V)) (π : V.obj) :
    (∃ i, V.mem i V.omega ∧ endlessAt V V.omega π f i x) ↔
      ¬relationWF V V.omega π (V.app f x) := by
  constructor
  · rintro ⟨i,_,t,S,a,s,p,q⟩ h
    obtain ⟨j,v,w⟩ := h S s ⟨i,p⟩
    obtain ⟨k,u,r⟩ := q _ v
    exact w k u (by rwa [map_at m a])
  unfold relationWF
  push Not
  rintro ⟨S,s,⟨i,r⟩,g⟩
  exact ⟨i,s _ r,_,S,(m.2 _ b).2,s,r,g⟩

theorem pointed.down (p : pointed V V.omega π f i U) (s : V.sub X U) :
    pointed V V.omega π f i X := ⟨p.1,fun _ a => p.2 _ (s _ a)⟩

theorem tangled.start (h : tangled V S U X) (s : SigmaC V S) (w : V.sub U (C V))
    (m : V.Map f (C V) (C V)) (d : ∀ x, V.mem x U → ¬relationWF V V.omega π (V.app f x)) :
    ∃ i Y, V.sub Y U ∧ tangled V S Y X ∧ pointed V V.omega π f i Y := by
  obtain ⟨_,r⟩ := V.relate V.omega U (push V.omega (push π (V.env f)))
    (fun z => endlessAt V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold endlessAt Bit Address; int16410)
  change V.Rel V.omega U _ (endlessAt V V.omega π f) at r
  obtain ⟨i,Y,b,a,p,q⟩ := h.pick s r fun x n => (endlessAt.exists_iff m (w _ n) π).mpr (d _ n)
  exact ⟨i,Y,p,a,b,q⟩

theorem tangled.follow (h : tangled V S U X) (s : SigmaC V S)
    (w : pointed V V.omega π f i U) :
    ∃ j Y, V.sub Y U ∧ tangled V S Y X ∧ pointed V V.omega π f j Y ∧
      ∀ x, V.mem x Y → ∃ t, V.atPair f x t ∧ Bit V π t i j := by
  obtain ⟨_,r⟩ := V.relate V.omega U (push V.omega (push π (push f (V.env i))))
    (fun z => endlessAt V (z 2) (z 3) (z 4) (z 0) (z 1) ∧
      ∃ t, V.atPair (z 4) (z 1) t ∧ Bit V (z 3) t (z 5) (z 0))
    (by unfold endlessAt Bit Address; int16410)
  change V.Rel V.omega U _ (fun j x => endlessAt V V.omega π f j x ∧
    ∃ t, V.atPair f x t ∧ Bit V π t i j) at r
  obtain ⟨j,Y,b,a,p,q⟩ := h.pick s r (by
    intro x n
    obtain ⟨t,Z,m,v,k,g⟩ := w.2 _ n
    obtain ⟨j,i₀,e⟩ := g _ k
    exact ⟨j,v _ i₀,⟨t,Z,m,v,i₀,g⟩,t,m,e⟩)
  exact ⟨j,Y,p,a,⟨b,fun _ n => (q _ n).1⟩,fun _ n => (q _ n).2⟩

end IU13B2.Dyadic.InternalTree.Loom
