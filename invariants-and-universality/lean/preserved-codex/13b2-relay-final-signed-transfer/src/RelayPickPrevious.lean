import RelayPickPatch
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


theorem boundedRows.domain (h : boundedRows V B X N) (k : V.sub B U) :
    boundedRows V U X N := by
  intro p e
  obtain ⟨_,_,m,n,rfl⟩ := h _ e
  exact ⟨_,_,k _ m,n,rfl⟩

theorem earlierSegments (o : V.Ordinal i) (k : Cut V B i A)
    (eq : segment V I A = G) (m : V.mem a i) (c : Cut V B (V.succ a) D) :
    segment V I D = segment V G D := by
  have u : V.sub (V.succ a) i := fun _ z => ((V.mem_succ _ _).mp z).elim (o.1 _ m _)
    (fun b => b.symm ▸ m)
  rw [←eq]
  exact Set.ext fun _ => ⟨fun x => ⟨⟨x.1,cut_inside c k u _ x.2⟩,x.2⟩,fun x => ⟨x.1.1,x.2⟩⟩

theorem tells.join (it : Iteration V P L T D₀)
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V P S J)
    (c : Cut V P i X) (d : Cut V P (V.succ i) Y)
    (k : Cut V B i A) (l : Cut V B (V.succ i) C₀)
    (g : Generic (internalOrder it.orderOn) G) (y : Generic (internalOrder it.orderOn) I)
    (eq : segment V I X = segment V G X)
    (h : tells V V.omega B Z S i N G)
    (p : segment V (projectedHit V K I) A = projectedHit V N G)
    (v : LocalFilter V C₀ R U (projectedHit V K I))
    (u : ∀ n, V.mem n V.omega →
      (observedBits V Z (projectedHit V K I) i n ↔ observedBits V S (segment V I Y) i n)) :
    tells V V.omega B Z S (V.succ i) K I := by
  rintro x x₀ _ rfl D e n n₀
  have t := V.laws.omegaTwo_spec.1.1.1 _ j _ m
  have w := (ord_mem V.laws.omegaTwo_spec.1.1 j).1 _ m
  rcases (V.mem_succ _ _).mp x₀ with z|rfl
  · rw [earlierSegments (ord_mem V.laws.omegaTwo_spec.1.1 t) k p z e,
      a.short it y c t w z n₀,eq,←a.short it g c t w z n₀]
    exact h _ z _ rfl D e _ n₀
  obtain rfl := cut_unique l e
  have s : V.sub (V.succ x) J := fun _ z => ((V.mem_succ _ _).mp z).elim (w _)
    (fun b => b.symm ▸ m)
  have f : segment V (projectedHit V K I) C₀ = projectedHit V K I :=
    Set.ext fun _ => ⟨fun b => b.1,fun b => ⟨b,(v.inside _ b).2⟩⟩
  rw [f,a.short it y d (next_coord t) s ((V.mem_succ _ _).mpr (.inr rfl)) n₀]
  exact u _ n₀

end IU13B2.Dyadic.InternalTree.Loom
