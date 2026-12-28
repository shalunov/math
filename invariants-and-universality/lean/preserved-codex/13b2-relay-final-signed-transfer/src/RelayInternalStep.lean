import RelayInternalCuts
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

def findsDense (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ D L p, V.mem D A → V.mem L A → V.mem p A →
    (∃ q, V.mem q D ∧ V.atPair L q p) → ∃ q, V.mem q A ∧ V.mem q D ∧ V.atPair L q p

theorem needDense (V : ZFCModel.{0}) : Needs V (findsDense V) := by
  apply (needsFour (V := V) (fun D L p _ q => V.mem q D ∧ V.atPair L q p)
    (by int16410)).gives
  exact fun _ j _ _ _ a b c => j _ _ _ _ a b c c

def runsTo (V : ZFCModel.{0}) (P L w a b : V.obj) :=
  ∃ i p j q D, a = V.ordered i p ∧ V.atPair w i D ∧ j = V.succ i ∧
    b = V.ordered j q ∧ V.atPair L q p ∧ (DenseOn V P L D → V.mem q D)

theorem to_dense_rows (d : findsDense V A) (o : OrderOn V P L) (m : V.mem L A)
    (r : V.Map w V.omega A) (s : ∀ x, V.mem x S ↔ V.mem x A ∧ V.mem x P)
    (b : V.Product V.omega S K) :
    ∃ u, V.Map u K K ∧ ∀ t, V.mem t K → runsTo V P L w t (V.app u t) := by
  obtain ⟨R,z⟩ := V.relate K K (push P (push L (V.env w)))
    (fun t => runsTo V (t 2) (t 3) (t 4) (t 0) (t 1)) (by unfold runsTo DenseOn; sets16410)
  change V.Rel K K R (runsTo V P L w) at z
  apply select z
  intro t j
  obtain ⟨i,p,h,k,rfl⟩ := (b _).mp j
  obtain ⟨a,f⟩ := (s _).mp k
  have e : ∃ q, V.mem q S ∧ V.atPair L q p ∧ (DenseOn V P L (V.app w i) → V.mem q (V.app w i)) := by
    by_cases c : DenseOn V P L (V.app w i)
    · obtain ⟨q,x,y,l⟩ := d _ _ _ (r.2 _ h).1 m a (c.2 p f)
      exact ⟨q,(s _).mpr ⟨x,c.1 _ y⟩,l,fun _ => y⟩
    exact ⟨p,k,o.refl _ f,fun v => (c v).elim⟩
  obtain ⟨q,x,y,l⟩ := e
  exact ⟨_,(product_entry b _ _).mpr ⟨V.laws.infinity.1.2 _ h,x⟩,
    i,p,_,q,_,rfl,(r.2 _ h).2,rfl,rfl,y,l⟩

end IU13B2.Dyadic.InternalTree.Loom
