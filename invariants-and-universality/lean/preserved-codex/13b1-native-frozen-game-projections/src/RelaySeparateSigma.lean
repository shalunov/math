import RelayHeightWorld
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

def tangled (V : ZFCModel.{0}) (S U X : V.obj) :=
  ¬∃ B, V.mem B S ∧ V.sub U B ∧ ∀ x, V.mem x X → ¬V.mem x B

theorem tangled.swap (h : tangled V S U X) (s : SigmaC V S) (x₀ : V.sub U (C V)) :
    tangled V S X U := by
  rintro ⟨B,b,p,q⟩
  obtain ⟨Y,y⟩ := V.cut (C V) (V.env B) (fun k => ¬V.mem (k 0) (k 1)) (by int16410)
  change ∀ x, V.mem x Y ↔ V.mem x (C V) ∧ ¬V.mem x B at y
  exact h ⟨Y,s.2.2.1 _ _ b y,fun x m => (y x).mpr
    ⟨x₀ _ m,q _ m⟩,fun x m l => ((y x).mp l).2 (p _ m)⟩

theorem tangled.nonempty (h : tangled V S U X) (s : SigmaC V S) :
    ∃ x, V.mem x U := by
  by_contra! e
  have op : COpen V V.empty := ⟨fun _ t => (V.laws.empty_spec _ t).elim,
    fun _ t => (V.laws.empty_spec _ t).elim⟩
  exact h ⟨_,s.2.1 _ op,fun _ t => (e _ t).elim,fun _ _ => V.laws.empty_spec _⟩

theorem tangled.pick {P : V.obj → V.obj → Prop}
    (h : tangled V S U X) (s : SigmaC V S)
    (d : V.Rel V.omega U R P) (u : ∀ x, V.mem x U → ∃ j, V.mem j V.omega ∧ P j x) :
    ∃ j Y, V.mem j V.omega ∧ tangled V S Y X ∧ V.sub Y U ∧ ∀ x, V.mem x Y → P j x := by
  by_contra e
  obtain ⟨_,q⟩ := V.relate V.omega S (push R (push U (V.env X)))
    (fun k => (∀ x, V.mem x (k 3) → V.atPair (k 2) (k 0) x → V.mem x (k 1)) ∧
      ∀ x, V.mem x (k 4) → ¬V.mem x (k 1)) (by int16410)
  change V.Rel V.omega S _ (fun j B => (∀ x, V.mem x U → V.atPair R j x → V.mem x B) ∧
    ∀ x, V.mem x X → ¬V.mem x B) at q
  obtain ⟨f,m,w⟩ := select q (by
    intro j b
    obtain ⟨Y,k⟩ := V.cut U (push R (V.env j))
      (fun l => V.atPair (l 1) (l 2) (l 0)) (by int16410)
    have g : ¬ tangled V S Y X := fun a =>
      e ⟨j,Y,b,a,fun _ p => ((k _).mp p).1,fun _ p =>
        (d.2 _ _ b ((k _).mp p).1).mp ((k _).mp p).2⟩
    obtain ⟨B,t,p,r⟩ := not_not.mp g
    exact ⟨B,t,fun _ a v => p _ ((k _).mpr ⟨a,v⟩),r⟩)
  have r : V.Map f V.omega (V.power (C V)) := ⟨m.1,fun _ b => ⟨s.1 _ (m.2 _ b).1,(m.2 _ b).2⟩⟩
  obtain ⟨B,k⟩ := union_of r
  apply h
  refine ⟨_,s.2.2.2.2 _ _ ⟨r,fun _ b => (m.2 _ b).1⟩ k,?_,?_⟩
  · intro x a
    obtain ⟨j,b,t⟩ := u _ a
    exact (k _).mpr ⟨j,b,(w _ b).1 _ a ((d.2 _ _ b a).mpr t)⟩
  intro x a t
  obtain ⟨j,b,z⟩ := (k _).mp t
  exact (w _ b).2 _ a z

end IU13B2.Dyadic.InternalTree.Loom
