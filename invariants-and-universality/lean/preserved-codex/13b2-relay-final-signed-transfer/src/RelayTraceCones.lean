import RelayTraceSyntax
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

def coneTransfer (V : ZFCModel.{0}) (X L P D T N : V.obj) :=
  (∀ z, V.mem z P → coherenceTest V D T X L z) ∧
  (∀ B z, DenseOn V X L B → V.mem z P → carrierTest V D T B z) ∧
  (∀ p q z B, V.atPair T p z → V.atPair L p q → (∀ x, V.mem x B ↔ x = q) →
    carrierTest V D T B z) ∧
  (∀ z B, V.mem z P → (∀ x, V.mem x B ↔ V.mem x X ∧ V.atPair N z x) →
    carrierTest V D T B z)

theorem coneTransfer_fo (X L P D T N : Nat) :
    Uniform (fun V s => coneTransfer V (s X) (s L) (s P) (s D) (s T) (s N)) := by
  unfold coneTransfer
  repeat first | apply coherent_fo | apply carrier_test_fo | apply denseF | apply memF | apply SyntaxAll.entryF | apply con | apply toF | apply allF | apply SyntaxAll.cond | apply eqF

def pairRoute (V : ZFCModel.{0}) (X L P D f g i j : V.obj) :=
  ∃ T N, tableCode V X P D f i T ∧ tableCode V P X L g j N ∧
    coneTransfer V X L P D T N ∧ coneTransfer V P D X L N T

theorem dPairRoute (V : ZFCModel.{0}) (X L P D f g i j : Nat) :
    V.D (fun s => pairRoute V (s X) (s L) (s P) (s D) (s f) (s g) (s i) (s j)) := by
  have h (x l p d t n : Nat) :
      V.D (fun s => coneTransfer V (s x) (s l) (s p) (s d) (s t) (s n)) :=
    ⟨_,(coneTransfer_fo x l p d t n).choose_spec V⟩
  unfold pairRoute
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  exact (dTableCode V (X+2) (P+2) (D+2) (f+2) (i+2) 1).both
    ((dTableCode V (P+2) (X+2) (L+2) (g+2) (j+2) 0).both
      ((h (X+2) (L+2) (P+2) (D+2) 1 0).both (h (P+2) (D+2) (X+2) (L+2) 0 1)))

theorem tableCode.first_hit (m : tableCode V X P L f i T)
    (k : V.atPair T p q) : V.mem p X ∧ V.mem q P := by
  obtain ⟨_,_,_,_,_,_,_,_,u⟩ := m
  exact ⟨((u _ _).mp k).1,((u _ _).mp k).2.1⟩

theorem coneTransfer.generic (M : Presentation O) (M' : Presentation O')
    (m : tableCode V M.carrier M'.carrier M'.edges f i T)
    (d : coneTransfer V M.carrier M.edges M'.carrier M'.edges T N)
    (b : Generic O' I) :
    Generic O (projectedHit V T I) ∧ I ⊆ projectedHit V N (projectedHit V T I) := by
  obtain ⟨z,k⟩ := b.nonempty
  have j := (M'.valid _).mpr (b.valid _ k)
  have meet (D) (a : DenseOn V M.carrier M.edges D) : ∃ p, V.mem p D ∧ p ∈ projectedHit V T I := by
    obtain ⟨p,x,y⟩ := carrier_test_sound M' (d.2.1 D z a j) b k
    exact ⟨_,y,x⟩
  obtain ⟨p,p₀,_⟩ := meet M.carrier ⟨fun _ => id,fun _ n => ⟨_,n,(graph_order M).refl _ n⟩⟩
  refine ⟨generic_joint M ⟨p,(M.valid _).mp p₀⟩ ?_ ?_ ?_ meet,?_⟩
  · exact fun _ ⟨_,_,h⟩ => (M.valid _).mp (m.first_hit h).1
  · rintro x ⟨r,h,u⟩ y l
    have e (q) : V.mem q (V.singleton y) ↔ q = y := (V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
    obtain ⟨q,t,w⟩ := carrier_test_sound M' (d.2.2.1 x y r _ u ((M.edge _ _).mpr l) e) b h
    exact (e q).mp w ▸ t
  · intro x v y w
    obtain ⟨q,_,a,h⟩ := coherence_sound M' (d.1 _ j) b k v w
    exact ⟨q,(M.edge _ _).mp a,(M.edge _ _).mp h⟩
  intro x v
  obtain ⟨B,u⟩ := V.cut M.carrier (push N (V.env x)) (fun s => V.atPair (s 1) (s 2) (s 0))
    (by int16410)
  obtain ⟨q,a,h⟩ := carrier_test_sound M'
    (d.2.2.2 x B ((M'.valid _).mpr (b.valid _ v)) u) b v
  exact ⟨q,a,((u _).mp h).2⟩

end IU13B2.Dyadic.InternalTree.Loom
