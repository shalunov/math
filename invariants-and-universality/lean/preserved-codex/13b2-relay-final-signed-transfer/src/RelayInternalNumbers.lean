import RelayInternalPair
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

def numberTable (V : ZFCModel.{0}) (π r H : V.obj) :=
  V.mem H (C V) ∧ ∀ n j, V.mem n V.omega → V.mem j V.omega → (Bit V π H n j ↔
    ∀ k, V.mem k V.omega → (Bit V π r k j ↔ ∃ m, V.mem m n ∧ Bit V π H m k))

def namesSubset (V : ZFCModel.{0}) (π r H j x : V.obj) :=
  ∀ k, V.mem k V.omega → (Bit V π r k j ↔ ∃ n, V.mem n x ∧ Bit V π H n k)

theorem Diagram.subset_iff (b : Diagram V π Y d r) (u : V.mem x (C V))
    (a : V.mem V.omega Y) (j : V.mem i V.omega)
    (m : ∀ n, V.mem n x → ∀ k, V.mem k V.omega → (Bit V π H n k ↔ V.app d k = n)) :
    namesSubset V π r H i x ↔ V.app d i = x := by
  constructor
  · intro h
    apply V.laws.ext
    intro y
    constructor
    · intro e
      obtain ⟨k,l,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ j).1 _ e)
      obtain ⟨n,v,s⟩ := (h _ l).mp ((b.bit _ _ l j).mpr e)
      rwa [(m n v k l).mp s]
    intro v
    obtain ⟨k,l,rfl⟩ := b.onto _ (b.transitive _ a _ ((V.laws.power_spec _ _).mp u y v))
    exact (b.bit _ _ l j).mp ((h _ l).mpr ⟨_,v,(m _ v k l).mpr rfl⟩)
  intro e k l
  rw [b.bit _ _ l j,e]
  refine ⟨fun v => ⟨_,v,(m _ v k l).mpr rfl⟩,?_⟩
  rintro ⟨n,v,s⟩
  rwa [(m n v k l).mp s]

theorem Diagram.numbers (b : Diagram V π Y d r) (g : Grid V π) (a : V.mem V.omega Y) :
    ∃ H, numberTable V π r H := by
  obtain ⟨H,h⟩ := V.cut V.omega (push π (V.env d))
    (fun s => ∃ n j, Address V (s 1) n j (s 0) ∧ V.atPair (s 2) j n) (by unfold Address; int16410)
  change ∀ x, V.mem x H ↔ V.mem x V.omega ∧ ∃ n j, Address V π n j x ∧ V.atPair d j n at h
  have t (n) (m : V.mem n V.omega) (j) (k : V.mem j V.omega) :
      Bit V π H n j ↔ V.app d j = n := by
    constructor
    · rintro ⟨x,y,z⟩
      obtain ⟨_,_,_,l,v⟩ := (h _).mp y
      obtain ⟨rfl,rfl⟩ := g.unique z l
      exact map_at b.list v
    intro e
    obtain ⟨x,y,z⟩ := g.total m k
    exact ⟨x,(h _).mpr ⟨y,n,j,z,e ▸ (b.list.2 _ k).2⟩,z⟩
  refine ⟨H,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),?_⟩
  intro n j m k
  exact (t n m j k).trans (b.subset_iff ((V.laws.power_spec _ _).mpr (V.omega_ord.1 _ m)) a k
    (fun _ i => t _ (V.omega_ord.1 _ m _ i))).symm

end IU13B2.Dyadic.InternalTree.Loom
