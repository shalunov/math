import RelayApproximation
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

abbrev Five (V : ZFCModel.{0}) := V.obj → V.obj → V.obj → V.obj → V.obj → Prop

def SelectsFour (V : ZFCModel.{0}) (H : V.obj) (J : Five V) (A : V.obj) :=
  Tuples V A → ∀ a b c d, V.mem a A → V.mem b A → V.mem c A → V.mem d A →
    (∃ z, V.mem z H ∧ J a b c d z) → ∃ z, V.mem z A ∧ J a b c d z

theorem selects_four (V : ZFCModel.{0}) (H : V.obj) (J : V.obj → Five V)
    (d : ∀ h a b c i j, V.D (fun s => J (s h) (s a) (s b) (s c) (s i) (s j))) :
    Enough V H (SelectsFour V H (J H)) := by
  have u := find3 V H
    (fun h x c i j => ∃ a b, x = V.ordered a b ∧ J h a b c i j) H
    (by intro h x c i j; apply D.some; apply D.some; apply D.both; apply D.orderedEq; apply d)
  apply u.apply
  rintro A _ g t x y w q a b c l ⟨z,m,n⟩
  obtain ⟨_,s,_,_,r,v⟩ := g t _ _ _ (t _ _ a b) c l ⟨_,m,x,y,rfl,n⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  exact ⟨_,s,v⟩

def uniformly (V : ZFCModel.{0}) (J : V.obj → V.obj → V.obj → Prop) (A : V.obj) :=
  Tuples V A → ∀ P L, V.mem P A → V.mem L A → J P L A

theorem uniform_tests (h : Universe V k χ H) (J : Ter V)
    (d : ∀ a b c i, V.D (fun s => J (s a) (s b) (s c) (s i))) :
    Enough V H (uniformly V (fun P L => SomeCuts V P L J)) := by
  have e := selects_four V H (fun _ p l x y z => DenseTest V J p l x y z) (by
    intro h p l x y z
    unfold DenseTest
    apply D.every; apply D.iff; apply D.atom; apply D.both; apply D.atom; apply d)
  apply e.apply
  intro A s w t P L i j x y a b
  obtain ⟨_,r⟩ := V.cut P (push L (push x (V.env y)))
    (fun e => J (e 1) (e 0) (e 2) (e 3)) (d 1 0 2 3)
  exact w t _ _ _ _ i j a b ⟨_,h.subset (s _ i) (fun _ z => ((r _).mp z).1),r⟩

theorem uniform_name_cuts (h : Universe V k χ H) :
    Enough V H (uniformly V (NameCuts V H)) := by
  have a := uniform_tests h (Test V) (dTest V)
  have b := uniform_tests h (Fork V) (dFork V)
  have u := selects_four V H (fun _ => Offer V)
    (fun _ => InternalTree.dOffer V)
  have v := selects_four V H (fun _ => RejectChild V) (fun _ => dRejectChild V)
  apply ((a.both b).both (u.both v)).apply
  intro A _ w t P L i j
  exact ⟨w.1.1 t P L i j,w.1.2 t P L i j,
    fun _ p x y => w.2.1 t _ p x y j,fun _ p x y => w.2.2 t _ p x y j⟩

end IU13B2.Dyadic.InternalTree.Loom
