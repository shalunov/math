import RelayUniformActual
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

open IU11121.Hull

theorem ciSatisfaction (θ : Formula) (Y : Nat) (ρ : Nat → Nat) :
    codesIn (fun V _ r => Sat V (r Y) (r ∘ ρ) θ) := by
  induction θ generalizing Y ρ with
  | eq i j => exact ciEq (ρ i) (ρ j)
  | mem i j => exact ciMem (ρ i) (ρ j)
  | bot =>
    apply ciChange (ciNot (ciEq 0 0))
    intro V H h r m
    exact ⟨fun n => (n rfl).elim,fun z => False.elim z⟩
  | imp _ _ a b => exact ciImp (a Y ρ) (b Y ρ)
  | all _ k =>
    apply ciChange (ciBall Y (k (Y+1) (push 0 (fun n => ρ n + 1))))
    intro V H h r m
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    have e : push x r ∘ push 0 (fun n => ρ n + 1) = push x (r ∘ ρ) := by
      funext n; cases n <;> rfl
    rw [e]; rfl

theorem ciDenseIn (P L D : Nat) :
    codesIn (fun V _ r => DenseOn V (r P) (r L) (r D)) :=
  ciAnd (ciSub D P) (ciBall P (ciBex (D+1) (ciEntry (L+2) 0 1)))

theorem ciLocalHits (U P L B : Nat) :
    codesIn (fun V _ r => Reading.Hits V (r P) (r L) (r U) (SetOf V (r B))) :=
  ciBall U (ciImp (ciDenseIn (P+1) (L+1) 0)
    (ciBex (B+1) (ciAnd (ciMem 0 (U+2)) (ciMem 0 1))))

end IU13B2.Dyadic.InternalTree.Loom
