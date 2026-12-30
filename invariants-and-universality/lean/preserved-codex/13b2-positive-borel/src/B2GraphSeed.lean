import B2OrderedGuard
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

def graphSeed (V : ZFCModel.{0}) (B i κ z t₀ a b : V.obj) :=
  (a = b ∧ (a = B ∨ V.mem a i ∨ a = κ)) ∨ a = z ∧ b = t₀

theorem graphSeed.agree (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (d : sameType V U C₀ S₀ B i m κ z t₀) (ow : V.mem V.omega i)
    (mw : V.mem m V.omega) (l : risingTuple V m κ z) (r : risingTuple V m κ t₀) :
    MarkAgreement V B (graphSeed V B i κ z t₀) := by
  classical
  intro s t p
  let left (n : Nat) := if s n = z ∧ t n = t₀ then B else s n
  let right (n : Nat) := if s n = z ∧ t n = t₀ then B else t n
  let index (n : Nat) := if s n = z ∧ t n = t₀ then 0 else n+1
  have g : pairSlots V B U i m κ z t₀ left right := by
    intro n
    by_cases q : s n = z ∧ t n = t₀
    · rw [show left n = B from ite_eq_left q,show right n = B from ite_eq_left q]
      exact ⟨h.mark,h.mark,.inl ⟨rfl,.inl rfl⟩⟩
    rw [show left n = s n from ite_eq_right q,show right n = t n from ite_eq_right q]
    obtain ⟨a,b⟩ := (p n).resolve_right q
    have u : V.mem (s n) U := by
      rcases b with b|b|b
      · exact b.symm ▸ h.mark
      · exact h.below _ (((sharp_actual_em_tail_sound h.tail).ord _ h.strip.cap).1 _ h.strip.above _ b)
      exact b.symm ▸ h.segment _ h.high
    exact ⟨u,a ▸ u,.inl ⟨a,b⟩⟩
  have sl : push z left ∘ index = s := by
    funext n
    by_cases q : s n = z ∧ t n = t₀
    · simp only [Function.comp_apply,index,ite_eq_left q,push]; exact q.1.symm
    simp [Function.comp_apply,index,q,push,left]
  have tr : push t₀ right ∘ index = t := by
    funext n
    by_cases q : s n = z ∧ t n = t₀
    · simp only [Function.comp_apply,index,ite_eq_left q,push]; exact q.2.symm
    simp [Function.comp_apply,index,q,push,right]
  intro φ
  have eq := d.graph h ow mw l r g (sharpRename index φ)
  unfold sharpSat at *
  rwa [sharp_class_rename,sharp_class_rename,sl,tr] at eq


end IU13B2.Dyadic.InternalTree.Loom
