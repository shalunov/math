import B2RangeIn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

def ordersImage : SharpBoundedFormula :=
  (sharpBMap 0 2 3).and
    ((SharpBoundedFormula.allMem 2 (.allMem 3 (.imp (.mem 1 0) (.allMem 5 (.allMem 6
      (.imp (sharpBAtPair 4 3 1) (.imp (sharpBAtPair 4 2 0) (.mem 1 0)))))))).and
      (.allMem 1 (.someMem 3 (sharpBAtPair 2 0 1))))

theorem ordersImage.sat (s : Nat → V.obj) :
    ordersImage.sat V s ↔ risingTuple V (s 2) (s 3) (s 0) ∧
      ∀ x, V.mem x (s 1) → ∃ r, V.mem r (s 2) ∧ V.atPair (s 0) r x := by
  unfold ordersImage risingTuple
  simp only [SharpBoundedFormula.sat_and,sharp_bmap_sat,SharpBoundedFormula.sat,
    SharpBoundedFormula.sat_someMem,sharp_bat_pair_sat,push]
  rw [and_assoc]
  refine and_congr_right fun m => and_congr ?_ Iff.rfl
  constructor
  · intro h i j s t p
    have a := m.2 _ s
    have b := m.2 _ t
    exact h i s j t p _ a.1 _ b.1 a.2 b.2
  intro h i s j t p x _ y _ a b
  rw [← map_at m a,← map_at m b]
  exact h i j s t p

def atOrdered (φ : Formula) : Formula :=
  .all (.imp ordersImage.compile (sharpRename (push 0 (fun i => i+4)) φ))

theorem atOrdered.sat (φ : Formula) (yc : sharpLiteralConstructible V B Y)
    (mc : sharpLiteralConstructible V B m) (kc : sharpLiteralConstructible V B κ)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B (push Y (push m (push κ s))) (atOrdered φ) ↔
      ∀ w, sharpLiteralConstructible V B w → risingTuple V m κ w →
        (∀ x, V.mem x Y → ∃ r, V.mem r m ∧ V.atPair w r x) → sharpSat V B (push w s) φ := by
  unfold atOrdered sharpSat
  rw [sharpClassSat]
  refine forall_congr' fun w => imp_congr_right fun wc => ?_
  have p := rowIn.push wc (rowIn.push yc (rowIn.push mc (rowIn.push kc sc)))
  rw [sharpClassSat,(ordersImage.absolute _ (sharp_literal_constructible_transitive V B) _ p).trans (ordersImage.sat _),sharp_class_rename]
  have e : (push w (push Y (push m (push κ s)))) ∘ push 0 (fun i => i+4) = push w s := by
    funext i
    cases i <;> rfl
  rw [e]
  exact ⟨fun g a b => g ⟨a,b⟩,fun g d => g d.1 d.2⟩


end IU13B2.Dyadic.InternalTree.Loom
