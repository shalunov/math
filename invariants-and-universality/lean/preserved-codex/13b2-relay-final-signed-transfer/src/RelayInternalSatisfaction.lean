import RelayInternalMinima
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

def diagramSat (V : ZFCModel.{0}) (π r W : V.obj) (s : Nat → V.obj) : Formula → Prop
  | .eq i j => sameEntry V π r (s i) (s j)
  | .mem i j => Bit V π r (s i) (s j)
  | .bot => False
  | .imp p q => diagramSat V π r W s p → diagramSat V π r W s q
  | .all p => ∀ n, V.mem n W → diagramSat V π r W (push n s) p

def inColumn (V : ZFCModel.{0}) (d Y U D : V.obj) :=
  V.sub U Y ∧ ∀ i, V.mem i D ↔ V.mem i V.omega ∧ V.mem (V.app d i) U

theorem Diagram.column (h : Diagram V π Y d r) (k : V.sub U Y) :
    ∃ D, V.mem D (C V) ∧ inColumn V d Y U D := by
  obtain ⟨D,m⟩ := V.cut V.omega (push d (V.env U))
    (fun s => ∃ x, V.atPair (s 1) (s 0) x ∧ V.mem x (s 2)) (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i V.omega ∧ ∃ x, V.atPair d i x ∧ V.mem x U at m
  refine ⟨D,(V.laws.power_spec _ _).mpr (fun _ i => ((m _).mp i).1),k,?_⟩
  intro i
  refine (m _).trans (and_congr_right ?_)
  intro j
  exact ⟨fun ⟨_,t,q⟩ => by rwa [map_at h.list t],fun t => ⟨_,(h.list.2 _ j).2,t⟩⟩

theorem Diagram.all (h : Diagram V π Y d r) : inColumn V d Y Y V.omega :=
  ⟨fun _ i => i, fun _ => ⟨fun i => ⟨i,(h.list.2 _ i).1⟩,And.left⟩⟩

theorem Diagram.sat (h : Diagram V π Y d r) (k : inColumn V d Y U D)
    (φ : Formula) (s : Nat → V.obj) (m : ∀ i, V.mem (s i) V.omega) :
    diagramSat V π r D s φ ↔ Sat V U (V.app d ∘ s) φ := by
  induction φ generalizing s with
  | eq i j => exact h.eq_iff (m i) (m j)
  | mem i j => exact h.bit _ _ (m i) (m j)
  | bot => exact Iff.rfl
  | imp p q i j => exact imp_congr (i s m) (j s m)
  | all p i =>
    have a (x) (j : V.mem x V.omega) :
        diagramSat V π r D (push x s) p ↔ Sat V U (push (V.app d x) (V.app d ∘ s)) p := by
      have e : V.app d ∘ push x s = push (V.app d x) (V.app d ∘ s) := by
        funext n
        cases n <;> rfl
      rw [←e]
      exact i _ (by rintro (_|n); exact j; exact m n)
    constructor
    · intro f y l
      obtain ⟨x,j,rfl⟩ := h.onto y (k.1 _ l)
      exact (a _ j).mp (f _ ((k.2 _).mpr ⟨j,l⟩))
    intro f x j
    obtain ⟨n,t⟩ := (k.2 _).mp j
    exact (a _ n).mpr (f _ t)

end IU13B2.Dyadic.InternalTree.Loom
