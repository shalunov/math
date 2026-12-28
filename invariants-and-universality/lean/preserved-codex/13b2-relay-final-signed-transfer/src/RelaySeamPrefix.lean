import RelayShelfWorld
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

def narrowsTo (V : ZFCModel.{0}) (P L p a q : V.obj) :=
  Bank13B2.Prefix V p a q ∧ V.atPair L p q ∧
  ∀ z, V.mem z P → early V z a →
    (V.atPair L p z → V.atPair L q z) ∧
    (V.atPair L z q → Bank13B2.common V P L p z)

def narrower (V : ZFCModel.{0}) (J P L : V.obj) :=
  ∀ p, V.mem p P → Bank13B2.Prefix V p J p ∧
    ∀ i, V.mem i J → ∃ q, V.mem q P ∧ narrowsTo V P L p i q

theorem ciCommonBelow (P L p z : Nat) : codesIn (fun V _ s =>
    Bank13B2.common V (s P) (s L) (s p) (s z)) :=
  ciBex P (ciAnd (ciEntry (L+1) 0 (p+1)) (ciEntry (L+1) 0 (z+1)))

theorem ciNarrowsTo (P L p a q : Nat) :
    codesIn (fun V _ s => narrowsTo V (s P) (s L) (s p) (s a) (s q)) :=
  ciAnd (ciPrefix p a q) (ciAnd (ciEntry L p q)
    (ciBall P (ciImp (ciShortSupport 0 (a+1)) (ciAnd
      (ciImp (ciEntry (L+1) (p+1) 0) (ciEntry (L+1) (q+1) 0))
      (ciImp (ciEntry (L+1) 0 (q+1)) (ciCommonBelow (P+1) (L+1) (p+1) 0))))))

theorem ciNarrower (J P L : Nat) :
    codesIn (fun V _ s => narrower V (s J) (s P) (s L)) :=
  ciBall P (ciAnd (ciPrefix 0 (J+1) 0)
    (ciBall (J+1) (ciBex (P+2) (ciNarrowsTo (P+3) (L+3) 2 1 0))))

theorem narrower.project (h : narrower V J P L) (n : V.mem i J) (m : V.mem p P)
    (k : Bank13B2.Prefix V p i q) : V.mem q P ∧ narrowsTo V P L p i q := by
  obtain ⟨_,z,b⟩ := (h p m).2 i n
  obtain rfl := prefix_eq k b.1
  exact ⟨z,b⟩

end IU13B2.Dyadic.InternalTree.Loom
