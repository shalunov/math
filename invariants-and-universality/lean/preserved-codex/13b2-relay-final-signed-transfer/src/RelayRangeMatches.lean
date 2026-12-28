import RelayRangeShelf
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

def limitedMatch (V : ZFCModel.{0}) (l : List Formula) (π : V.obj)
    (a : Plate V) (r D P L : V.obj) (s : Fin 24 → V.obj) :=
  ∃ T f, downwardClosed V π r T ∧ V.sub T D ∧ columnLink V π a.r a.D r T f ∧
    ∀ u : Fin 5 → V.obj, (∀ i, V.mem (u i) (C V)) →
    ∀ v : Fin 5 → V.obj, (∀ i, V.mem (v i) (C V)) →
    (∀ i, linkedIndices V π a.D T f (u i) (v i)) →
      ∀ θ ∈ l,
        diagramSat V π r D (entryLine v P L (readWindow s)) θ ↔
          diagramSat V π a.r V.omega (entryLine u a.p a.l (readWindow a.s)) θ

theorem limitedMatch_iff {a : Plate V} (m : V.mem a.D (C V)) (l : List Formula)
    (π r D P L : V.obj) (s : Fin 24 → V.obj) :
    limitedMatch V l π a r D P L s ↔ matchesPanel V l π a r D P L s := by
  constructor
  · rintro ⟨T,f,d,t,u,h⟩
    exact ⟨T,f,d,t,u,fun x y w => h x (fun i => below_real m (w i).1)
      y (fun i => below_real d.1 (w i).2.1) w⟩
  rintro ⟨T,f,d,t,u,h⟩
  exact ⟨T,f,d,t,u,fun x _ y _ => h x y⟩

def plateAt (V : ZFCModel.{0}) (s : Nat → V.obj) (r D p l : Nat) (κ : Fin 24 → Nat) :
    Plate V := ⟨s r,s D,s p,s l,s ∘ κ⟩

theorem liftable.matches (l : List Formula) (a b c d : Nat) (ι : Fin 24 → Nat)
    (r D P L : Nat) (κ : Fin 24 → Nat) :
    liftable (fun V _ π s => limitedMatch V l π (plateAt V s a b c d ι)
      (s r) (s D) (s P) (s L) (s ∘ κ)) := by
  unfold limitedMatch
  apply liftable.allowed
  · exact fun _ _ _ _ _ ⟨_,h,_⟩ => h.1
  apply liftable.allowed
  · exact fun _ _ _ _ _ h => h.2.2.1.real
  apply liftable.both (liftable.down (r+2) 1)
  apply liftable.both (liftable.sub 1 (D+2))
  apply liftable.both (liftable.link (a+2) (b+2) (r+2) 1 0)
  apply liftable.allBlock
  intro ρ χ
  apply liftable.allBlock
  intro σ ν
  let t := σ ∘ ρ
  apply liftable.imp
  · apply liftable.allFin
    exact fun i => liftable.linked (t (b+2)) (t 1) (t 0) (σ (χ i)) (ν i)
  apply liftable.allList
  intro θ _
  exact (liftable.onColumn (t (r+2)) (t (D+2)) (t (P+2)) (t (L+2)) ν
    (fun i => t (κ i+2)) θ).iff (liftable.onNumbers (t (a+2)) (t (c+2)) (t (d+2))
      (σ ∘ χ) (fun i => t (ι i+2)) θ)

end IU13B2.Dyadic.InternalTree.Loom
