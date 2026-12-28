import RelayEquality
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

def localForce (V : ZFCModel.{0}) (H L t : V.obj) : Formula → V.obj → Prop
  | .eq i j, p => ∃ x y, Fragment.At V t i x ∧ Fragment.At V t j y ∧ Bisim V L p x y
  | .mem i j, p => ∃ x y, Fragment.At V t i x ∧ Fragment.At V t j y ∧ Seek V L p x y
  | .bot, _ => False
  | .imp a b, p => ∀ q, V.atPair L q p → localForce V H L t a q →
      ∃ r, V.atPair L r q ∧ localForce V H L t b r
  | .all a, p => ∀ x, V.mem x H → ∀ q, V.atPair L q p →
      ∃ r, V.atPair L r q ∧ localForce V H L (V.ordered x t) a r

theorem dLocalForce (V : ZFCModel.{0}) (φ : Formula) (H L t p : Nat) :
    V.D (fun s => localForce V (s H) (s L) (s t) φ (s p)) := by
  induction φ generalizing H L t p with
  | eq i j | mem i j =>
    simp only [localForce]
    apply D.some
    apply D.some
    apply (at_def V i (t+2) 1).both
    apply (at_def V j (t+2) 0).both
    first | apply dBisim | apply dSeek
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp a b ih jh =>
    simp only [localForce]
    apply D.every
    apply D.imp (D.atPair V (L+1) 0 (p+1))
    apply D.imp (ih (H+1) (L+1) (t+1) 0)
    apply D.some
    exact (D.atPair V (L+2) 0 1).both (jh (H+2) (L+2) (t+2) 0)
  | all a ih =>
    refine D.congr (P := fun s => ∀ x, V.mem x (s H) → ∀ y, y = V.ordered x (s t) →
      ∀ q, V.atPair (s L) q (s p) → ∃ r, V.atPair (s L) r q ∧
        localForce V (s H) (s L) y a r) ?_ (fun _ => by simp [localForce])
    apply D.every
    apply D.imp (D.atom V 0 (H+1))
    apply D.every
    apply D.imp (D.orderedEq V 0 1 (t+2))
    apply D.every
    apply D.imp (D.atPair V (L+3) 0 (p+3))
    apply D.some
    exact (D.atPair V (L+4) 0 1).both (ih (H+4) (L+4) 2 0)

theorem lower_force (M : Presentation O) (d : Refines O q p)
    (h : localForce V H M.edges t φ p) : localForce V H M.edges t φ q := by
  cases φ with
  | eq => obtain ⟨x,y,a,b,r⟩ := h; exact ⟨_,_,a,b,lower M r d⟩
  | mem =>
    obtain ⟨x,y,a,b,r⟩ := h
    exact ⟨_,_,a,b,(seek_at M d.1).mpr (((seek_at M d.2.1).mp r).mono d)⟩
  | bot => exact h
  | imp => exact fun _ r => h _ ((M.edge _ _).mpr (((M.edge _ _).mp r).trans d))
  | all => exact fun x i _ r => h x i _ ((M.edge _ _).mpr (((M.edge _ _).mp r).trans d))

end IU13B2.Dyadic.InternalTree.Loom
