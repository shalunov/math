import RelayImageGraph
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

def separatedSequence (V : ZFCModel.{0}) (F : V.obj) :=
  ∀ i j, V.mem i V.omega → V.mem j V.omega → ∀ x,
    V.mem x (V.app F i) → V.mem x (V.app F j) → i = j

structure binaryKernel (V : ZFCModel.{0}) (K : V.obj) : Prop where
  bound : ∀ t, V.mem t K → ∃ x B, V.mem x (C V) ∧ V.sub B (C V) ∧ t = V.ordered x B
  unit : ∀ x, V.mem x (C V) → V.atPair K x (C V)
  zero : ∀ x, V.mem x (C V) → ¬V.atPair K x V.empty
  additive : ∀ x, V.mem x (C V) → ∀ F U, V.Map F V.omega (V.power (C V)) →
    separatedSequence V F → UnionOf V F U →
      (V.atPair K x U ↔ ∃ n, V.mem n V.omega ∧ V.atPair K x (V.app F n)) ∧
      ∀ i j, V.mem i V.omega → V.mem j V.omega →
        V.atPair K x (V.app F i) → V.atPair K x (V.app F j) → i = j
  measurable : ∀ B, BorelC V B → Event V (fun x => V.atPair K x B)

theorem dirac_exists (m : BorelMap V f) :
    ∃ K, binaryKernel V K ∧ ∀ x B, V.mem x (C V) → V.sub B (C V) →
      (V.atPair K x B ↔ V.mem (V.app f x) B) := by
  obtain ⟨K,r⟩ := V.relate (C V) (V.power (C V)) (V.env f)
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ V.mem y (s 1)) (by int16410)
  change V.Rel (C V) (V.power (C V)) K (fun x B => ∃ y, V.atPair f x y ∧ V.mem y B) at r
  have k (x B) (i : V.mem x (C V)) (b : V.sub B (C V)) :
      V.atPair K x B ↔ V.mem (V.app f x) B :=
    (r.2 _ _ i ((V.laws.power_spec _ _).mpr b)).trans
      ⟨fun ⟨_,p,q⟩ => (map_at m.1 p).symm ▸ q,fun e => ⟨_,(m.1.2 _ i).2,e⟩⟩
  refine ⟨_,⟨?_,fun _ i => (k _ _ i (refl _)).mpr (m.1.2 _ i).1,?_,?_,?_⟩,k⟩
  · intro t a
    obtain ⟨_,_,u,v,w⟩ := r.1 _ a
    exact ⟨_,_,u,(V.laws.power_spec _ _).mp v,w⟩
  · intro x i a
    exact V.laws.empty_spec _ ((k _ _ i (fun _ e => (V.laws.empty_spec _ e).elim)).mp a)
  · intro x i F U a d z
    have y (n) (j : V.mem n V.omega) := (V.laws.power_spec _ _).mp (a.2 _ j).1
    have u : V.sub U (C V) := by
      intro t e
      obtain ⟨_,j,b⟩ := (z _).mp e
      exact y _ j _ b
    rw [k _ _ i u,z]
    exact ⟨exists_congr fun _ => and_congr_right fun j => (k _ _ i (y _ j)).symm,
      fun _ _ j l b c => d _ _ j l _ ((k _ _ i (y _ j)).mp b) ((k _ _ i (y _ l)).mp c)⟩
  intro B b
  have q : Event V (fun x => V.mem x B) := ⟨B,b,fun _ _ => Iff.rfl⟩
  exact (pull_event m q).agree fun _ i => (k _ _ i b.1).symm

def kernelHit (V : ZFCModel.{0}) (A K x : V.obj) :=
  ∃ B, (∀ y, V.mem y B ↔ V.mem y (C V) ∧ V.atPair A x y) ∧ V.atPair K x B

def kernelTests (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ K, binaryKernel V K → Event V (kernelHit V A K)

theorem kernelTests.graph (h : kernelTests V A) (m : BorelMap V f) :
    Event V (fun x => V.atPair A x (V.app f x)) := by
  obtain ⟨_,k,r⟩ := dirac_exists m
  apply (h _ k).agree
  intro x i
  constructor
  · rintro ⟨B,p,v⟩
    exact ((p _).mp ((r _ _ i (fun _ b => ((p _).mp b).1)).mp v)).2
  intro q
  obtain ⟨B,p⟩ := V.cut (C V) (push A (V.env x))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  exact ⟨_,p,(r _ _ i (fun _ b => ((p _).mp b).1)).mpr ((p _).mpr ⟨(m.1.2 _ i).1,q⟩)⟩

end IU13B2.Dyadic.InternalTree.Loom
