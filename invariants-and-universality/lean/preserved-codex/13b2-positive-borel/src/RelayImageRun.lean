import RelayImageVerdict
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

def fixRow (V : ZFCModel.{0}) (o L K n U Y : V.obj) :=
  V.sub Y U ∧ decidedAt V o L K n Y ∧
    ∀ x y, V.mem x Y → V.mem y Y → (V.mem n x ↔ V.mem n y)

theorem noSplit.fix (h : noSplit V S f U X) (s : SigmaC V S)
    (c : Circuit V V.omega L R g) (a : V.sub U (C V)) (m : V.mem n V.omega) (K : V.obj) :
    ∃ B, noSplit V S f B X ∧ fixRow V V.omega L K n U B := by
  obtain ⟨D,d⟩ := V.cut U (V.env n) (fun z => V.mem (z 1) (z 0)) (by int16410)
  obtain ⟨Y,u,v,w⟩ := h.partition s D
  obtain ⟨B,b,z,r⟩ := v.verdict s c (fun _ i => a _ (u _ i)) m K
  refine ⟨B,z,fun _ i => u _ (b _ i),r,?_⟩
  intro x y i j
  rcases w with t|t
  · exact iff_of_true ((d _).mp (t _ (b _ i))).2 ((d _).mp (t _ (b _ j))).2
  exact iff_of_false (fun p => t _ (b _ i) ((d _).mpr ⟨u _ (b _ i),p⟩))
    (fun p => t _ (b _ j) ((d _).mpr ⟨u _ (b _ j),p⟩))

def fixBoth (V : ZFCModel.{0}) (o L K P Q n U X Y Z : V.obj) :=
  fixRow V o L K n U Y ∧ fixRow V o P Q n X Z

theorem dTwinFix (V : ZFCModel.{0}) (o L K P Q n x y : Nat) :
    V.D (fun s => twinStep V (fixBoth V (s o) (s L) (s K) (s P) (s Q)) (s n) (s x) (s y)) := by
  unfold twinStep fixBoth fixRow decidedAt Lit Settled Downward Dark
  int16410

theorem noSplit.run (h : noSplit V S f U X) (s : SigmaC V S) (m : V.Map f (C V) (C V))
    (u : V.sub U (C V)) (v : V.sub X (C V)) (c : Circuit V V.omega L R g)
    (c' : Circuit V V.omega P T b) (K Q : V.obj) :
    ∃ y z, nestedRows V U y ∧ nestedRows V X z ∧ ∀ n, V.mem n V.omega →
      noSplit V S f (V.app y n) (V.app z n) ∧
      fixBoth V V.omega L K P Q n (V.app y n) (V.app z n) (V.app y (V.succ n)) (V.app z (V.succ n)) := by
  obtain ⟨H,a⟩ := V.cartesian (V.power U) (V.power X)
  obtain ⟨A,j⟩ := V.cut H (push S (V.env f)) (fun t =>
    ∃ y z, t 0 = V.ordered y z ∧ noSplit V (t 1) (t 2) y z) (by unfold noSplit; int16410)
  change ∀ i, V.mem i A ↔ V.mem i H ∧ ∃ y z, i = V.ordered y z ∧ noSplit V S f y z at j
  have eq (y z) : V.mem (V.ordered y z) A ↔ V.sub y U ∧ V.sub z X ∧ noSplit V S f y z := by
    rw [j,show V.mem (V.ordered y z) H ↔ _ from product_entry a y z,V.laws.power_spec,V.laws.power_spec]
    constructor
    · rintro ⟨⟨y₀,z₀⟩,_,_,r,t⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
      exact ⟨y₀,z₀,t⟩
    exact fun ⟨i,k,p⟩ => ⟨⟨i,k⟩,_,_,rfl,p⟩
  obtain ⟨D,t⟩ := V.cartesian V.omega A
  obtain ⟨_,r⟩ := V.relate D D (push V.omega (push L (push K (push P (V.env Q)))))
    (fun s => indexedStep V (twinStep V (fixBoth V (s 2) (s 3) (s 4) (s 5) (s 6))) (s 0) (s 1))
    (by
      unfold indexedStep
      repeat first | apply dTwinFix | apply ZFCModel.D.some | apply ZFCModel.D.orderedEq |
        apply ZFCModel.D.succEq | apply ZFCModel.D.both)
  change V.Rel D D _ (indexedStep V (twinStep V (fixBoth V V.omega L K P Q))) at r
  obtain ⟨y,z,y₀,z₀,_,_,w⟩ := pairedWalk a (fun _ q => ((j _).mp q).1) t r (by
    intro n y z i q
    obtain ⟨p,o,d⟩ := (eq _ _).mp q
    obtain ⟨Y,h₀,h₁⟩ := d.fix s c (fun _ k => u _ (p _ k)) i K
    obtain ⟨Z,h₂,h₃⟩ := (h₀.swap s m (fun _ k => u _ (p _ (h₁.1 _ k)))).fix s c' (fun _ k => v _ (o _ k)) i Q
    exact ⟨Y,Z,(eq _ _).mpr ⟨fun _ k => p _ (h₁.1 _ k),fun _ k => o _ (h₃.1 _ k),
      h₂.swap s m (fun _ k => v _ (o _ (h₃.1 _ k)))⟩,h₁,h₃⟩)
    ((eq U X).mpr ⟨refl _,refl _,h⟩)
  have e (n) (i : V.mem n V.omega) := (eq _ _).mp (w _ i).1
  exact ⟨y,z,⟨y₀,fun _ i => (e _ i).2.2.nonempty s,fun _ i => (w _ i).2.1.1⟩,
    ⟨z₀,fun _ i => ((e _ i).2.2.swap s m (fun _ k => u _ ((e _ i).1 _ k))).nonempty s,
      fun _ i => (w _ i).2.2.1⟩,fun _ i => ⟨(e _ i).2.2,(w _ i).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
