import RelayQueries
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

def querySets (V : ZFCModel.{0}) (H P L : V.obj) (J : Ter V) (A : V.obj) :=
  ∀ t, V.mem t A → ∃ B, V.mem B A ∧ ∀ p, V.mem p B ↔ V.mem p P ∧ J H L t p

theorem queries (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) (J : Ter V)
    (d : ∀ a b c i, V.D (fun s => J (s a) (s b) (s c) (s i))) :
    Enough V H (querySets V H P L J) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push P (push L (V.env H)))
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ ∀ p, V.mem p (s 1) ↔
      V.mem p (s 2) ∧ J (s 4) (s 3) x p) (by
      apply D.some; apply D.some; apply D.both; apply D.orderedEq
      apply D.every; apply D.iff; apply D.atom; apply D.both; apply D.atom; apply d)
  apply (Fragment.collect t r).apply
  intro A _ g x a
  obtain ⟨_,u⟩ := V.cut P (push H (push L (V.env x)))
    (fun e => J (e 1) (e 2) (e 3) (e 0)) (d 1 2 3 0)
  obtain ⟨_,m,_,_,v,l⟩ := g _ _ a a ⟨_,h.subset p (fun _ z => ((u _).mp z).1),x,x,rfl,u⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨_,m,l⟩

theorem find_counter (V : ZFCModel.{0}) (H L : V.obj) (φ : Formula) :
    Enough V H (Finds V H (localCounter V φ H L)) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push H (V.env L))
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ localCounter V φ (s 2) (s 3) x y (s 1)) (by
      apply D.some; apply D.some; apply D.both; apply D.orderedEq; apply dLocalCounter)
  apply (Fragment.collect t r).apply
  rintro A _ g x y a b ⟨z,u,w⟩
  obtain ⟨_,m,_,_,v,l⟩ := g _ _ a b ⟨z,u,x,y,rfl,w⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨_,m,l⟩

def localQueries (V : ZFCModel.{0}) (H P L : V.obj) : Formula → V.obj → Prop
  | .imp a b, A => querySets V H P L (posOrNeg V a) A ∧
      querySets V H P L (posOrNeg V b) A ∧ localQueries V H P L a A ∧ localQueries V H P L b A
  | .all a, A => querySets V H P L (posOrNeg V a) A ∧
      querySets V H P L (allOrCounter V a) A ∧ Finds V H (localCounter V a H L) A ∧
      localQueries V H P L a A
  | _, _ => True

theorem enough_queries (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) (φ : Formula) :
    Enough V H (localQueries V H P L φ) := by
  have q (a) := queries h p L (posOrNeg V a) (dPosOrNeg V a)
  induction φ with
  | eq | mem | bot => exact Enough.base fun _ _ => trivial
  | imp a b i j => exact (q a).both ((q b).both (i.both j))
  | all a i => exact (q a).both ((queries h p L (allOrCounter V a) (dAllOrCounter V a)).both
      ((find_counter V H L a).both i))

end IU13B2.Dyadic.InternalTree.Loom
