import B2MarkedEvery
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

def testOrdinal : SharpBoundedFormula :=
  (SharpBoundedFormula.allMem 0 (sharpBSub 0 1)).and
    ((SharpBoundedFormula.allMem 0 (.allMem 0 (sharpBSub 0 1))).and
      (.allMem 0 (.allMem 1 ((SharpBoundedFormula.eq 1 0).or
        ((SharpBoundedFormula.mem 1 0).or (.mem 0 1))))))

theorem testOrdinal.sat (s : Nat → V.obj) : testOrdinal.sat V s ↔ V.Ordinal (s 0) := by
  unfold testOrdinal
  simp only [SharpBoundedFormula.sat_and,SharpBoundedFormula.sat,SharpBoundedFormula.sat_or,push,sharpBSub]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun x y p q => c x p y q⟩,
    fun ⟨a,b,c⟩ => ⟨a,b,fun x p y q => c x y p q⟩⟩

def thresholdSlot : Formula :=
  sharpFEx (sharpFAnd testOrdinal.compile
    (sharpRename (push 1 (push 0 (fun _ => 3))) (labelSlot 0 true)))

theorem thresholdSlot.spec (sc : ∀ n, sharpLiteralConstructible V B (s n))
    (uc : sharpLiteralConstructible V B u) :
    sharpSat V B (push u s) thresholdSlot ↔
      ∃ θ, V.Ordinal θ ∧ properLabel V B (s 1) θ u true := by
  unfold thresholdSlot
  rw [sharp_sat_exist]
  have test θ (t₀ : sharpLiteralConstructible V B θ) :
      sharpSat V B (push θ (push u s))
        (sharpFAnd testOrdinal.compile (sharpRename (push 1 (push 0 (fun _ => 3))) (labelSlot 0 true))) ↔
      V.Ordinal θ ∧ properLabel V B (s 1) θ u true := by
    have d := rowIn.push t₀ (rowIn.push uc sc)
    rw [sharp_sat_and]
    refine and_congr ((testOrdinal.absolute _ (sharp_literal_constructible_transitive V B) _ d).trans
      (testOrdinal.sat _)) ?_
    refine (sharp_class_rename _ _ _ _ _).trans ?_
    have p : ∀ n, sharpLiteralConstructible V B (push θ (fun _ => s 1) n) :=
      rowIn.push t₀ (fun _ => sc 1)
    have e : push θ (push u s) ∘ push 1 (push 0 (fun _ => 3)) = push u (push θ (fun _ => s 1)) := by
      funext n
      rcases n with _|_|n <;> rfl
    rw [e]
    exact labelSlot.iff 0 true p uc
  exact ⟨fun ⟨θ,l,h⟩ => ⟨θ,(test θ l).mp h⟩,fun ⟨θ,l,h⟩ => by
    have u' := sharp_literal_constructible_all_ordinals V B l
    exact ⟨θ,u',(test θ u').mpr ⟨l,h⟩⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
