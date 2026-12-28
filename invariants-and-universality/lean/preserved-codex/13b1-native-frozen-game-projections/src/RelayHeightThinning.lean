import RelayHeightCode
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

theorem highAt.next (h : highAt V V.omega V.omegaOne π A i) :
    ∃ j B, V.mem j V.omega ∧ V.sub B A ∧ (∀ x, V.mem x B → Bit V π x i j) ∧
      highAt V V.omega V.omegaOne π B j := by
  obtain ⟨R,d⟩ := V.relate V.omega V.omegaOne (push V.omega (push π (push A (V.env i))))
    (fun s => ∃ x, V.mem x (s 4) ∧ Bit V (s 3) x (s 5) (s 0) ∧
      reachesHeight V (s 2) (s 3) x (s 0) (s 1)) (by unfold reachesHeight Bit Address; int16410)
  change V.Rel V.omega V.omegaOne R (fun j a => ∃ x, V.mem x A ∧ Bit V π x i j ∧
    reachesHeight V V.omega π x j a) at d
  obtain ⟨j,b,w⟩ := Rise.frequent (R := R) ⟨d.1,fun _ _ _ _ => Iff.rfl⟩ (by
    intro α m
    obtain ⟨a,_,u,v,_⟩ := h _ m
    obtain ⟨_,x,k,l,y,t⟩ := h _ u
    obtain ⟨j,p,e,r⟩ := t.lower k l
    exact ⟨j,a,p,u,v,(d.2 _ _ p u).mpr ⟨x,y,e,r⟩⟩)
  obtain ⟨B,z⟩ := V.cut A (push π (push i (V.env j)))
    (fun s => Bit V (s 1) (s 0) (s 2) (s 3)) (by unfold Bit Address; int16410)
  refine ⟨_,_,b,fun _ m => ((z _).mp m).1,fun _ m => ((z _).mp m).2,?_⟩
  intro α m
  obtain ⟨a,p,q,l⟩ := w _ m
  obtain ⟨x,y,e,r⟩ := (d.2 _ _ b p).mp l
  exact ⟨a,x,p,q,(z _).mpr ⟨y,e⟩,r⟩

theorem highAt.thin {P : V.obj → V.obj → Prop} (h : highAt V V.omega V.omegaOne π A i)
    (d : V.Rel V.omega A R P) (u : ∀ x, V.mem x A → ∃ j, V.mem j V.omega ∧ P j x) :
    ∃ j B, V.mem j V.omega ∧ V.sub B A ∧ (∀ x, V.mem x B → P j x) ∧
      highAt V V.omega V.omegaOne π B i := by
  obtain ⟨L,v⟩ := V.relate V.omega V.omegaOne (push V.omega (push π (push A (push R (V.env i)))))
    (fun s => ∃ x, V.mem x (s 4) ∧ V.atPair (s 5) (s 0) x ∧
      reachesHeight V (s 2) (s 3) x (s 6) (s 1)) (by
      unfold reachesHeight Bit Address; int16410)
  change V.Rel V.omega V.omegaOne L (fun j a => ∃ x, V.mem x A ∧ V.atPair R j x ∧
    reachesHeight V V.omega π x i a) at v
  obtain ⟨j,b,w⟩ := Rise.frequent (R := L) ⟨v.1,fun _ _ _ _ => Iff.rfl⟩ (by
    intro α m
    obtain ⟨a,x,l,t,y,r⟩ := h _ m
    obtain ⟨j,p,e⟩ := u _ y
    exact ⟨_,_,p,l,t,(v.2 _ _ p l).mpr ⟨x,y,(d.2 _ _ p y).mpr e,r⟩⟩)
  obtain ⟨B,z⟩ := V.cut A (push R (V.env j))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  refine ⟨_,_,b,fun _ m => ((z _).mp m).1,fun _ m =>
    (d.2 _ _ b ((z _).mp m).1).mp ((z _).mp m).2,?_⟩
  intro α m
  obtain ⟨a,p,q,l⟩ := w _ m
  obtain ⟨x,y,e,r⟩ := (v.2 _ _ b p).mp l
  exact ⟨a,x,p,q,(z _).mpr ⟨y,e⟩,r⟩

end IU13B2.Dyadic.InternalTree.Loom
