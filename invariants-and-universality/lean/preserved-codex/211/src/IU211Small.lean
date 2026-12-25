import IU211SmallBaire
import IU211CatAction
import IU211Base

/-! Least-Supports.tex 125–140. The two actual stabilizers for the fair array. -/
open Set Filter MeasureTheory InvariantsUniversality.RowPermutation
noncomputable section
namespace InvariantsUniversality.RowCore

variable {κ : Type*} {part : ℕ → κ}

namespace Small

def translate (σ : Perm) (p : ∀ i, part (σ i) = part i) (g : G part) : G part :=
  ofPerm (σ.trans (permOf g)) fun i => (g.property.2.2 (σ i)).trans (p i)

lemma translate_cont (σ : Perm) (p : ∀ i, part (σ i) = part i) : Continuous (translate σ p) := by
  have a : Continuous (fun g : G part => fun i => g.val.1 (σ i)) :=
    continuous_pi fun i => (continuous_apply (σ i)).comp continuous_subtype_val.fst
  have b : Continuous (fun g : G part => fun i => σ.symm (g.val.2 i)) :=
    continuous_pi fun i => (continuous_of_discreteTopology (f := σ.symm)).comp
      ((continuous_apply i).comp continuous_subtype_val.snd)
  exact (a.prodMk b).subtype_mk (fun g => (translate σ p g).property)

lemma inv_part {σ : Perm} (p : ∀ i, part (σ i) = part i) (i : ℕ) :
    part (σ.symm i) = part i := (p (σ.symm i)).symm.trans (congrArg part (σ.apply_symm_apply i))

lemma undo (σ : Perm) (p : ∀ i, part (σ i) = part i) (g : G part) :
    translate σ.symm (inv_part p) (translate σ p g) = g := by
  apply Subtype.ext
  change ((fun i => g.val.1 (σ (σ.symm i))),fun i => σ (σ.symm (g.val.2 i))) = g.val
  simp

def perm_shift (σ : Perm) (p : ∀ i, part (σ i) = part i) : G part ≃ₜ G part where
  toFun := translate σ p
  invFun := translate σ.symm (inv_part p)
  left_inv := undo σ p
  right_inv := undo σ.symm (inv_part p)
  continuous_toFun := translate_cont σ p
  continuous_invFun := translate_cont σ.symm (inv_part p)

def flip_shift (g : ℕ → ℕ) : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toFun h i := h i ^^^ g i
  invFun h i := h i ^^^ g i
  left_inv h := funext fun i => by simp
  right_inv h := funext fun i => by simp
  continuous_toFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun n => n ^^^ g i)).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun n => n ^^^ g i)).comp (continuous_apply i)

lemma flip_comp (g h : ℕ → ℕ) (x : Ω) : flip (flip_shift g h) x = flip g (flip h x) := by
  funext i j
  change (x i j != (h i ^^^ g i).testBit j) = ((x i j != (h i).testBit j) != (g i).testBit j)
  rw [Nat.testBit_xor, Bool.bne_assoc]

end Small

theorem perm_small (part : ℕ → κ) (f : Ω → C) (mf : Measurable f)
    (k : ℕ → Ω → C) (mk : ∀ i, Measurable (k i))
    (h : ∀ σ : Perm, (∀ i, part (σ i) = part i) → ∀ᵐ x ∂μ, ∃ i, k i x = f (act σ x))
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Window, ∀ σ : Perm, (∀ i, part (σ i) = part i) → (∀ i ∈ F, σ i = i) →
      1 - ε ≤ μ.real {x | f x = f (act σ x)} := by
  obtain ⟨U,ho,⟨z,hz⟩,b⟩ := Small.open_piece (fun g : G part => act (permOf g))
    (continuous_act part).measurable (fun _ => ⟨act_meas _,act_law _⟩)
    f mf k mk (fun g => h _ g.property.2.2) he
  obtain ⟨F,hF⟩ := perm_neighborhood U z ho hz
  refine ⟨F, fun σ p hp => (b _ (act_meas σ) (Small.perm_shift σ p) (fun _ _ => rfl)
    ⟨z,hz,hF _ ?_⟩).le⟩
  exact fun i hi => congrArg z.val.1 (hp i hi)

theorem flip_small (f : Ω → C) (mf : Measurable f)
    (k : ℕ → Ω → C) (mk : ∀ i, Measurable (k i))
    (h : ∀ g : ℕ → ℕ, ∀ᵐ x ∂μ, ∃ i, k i x = f (flip g x))
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Window, ∀ g : ℕ → ℕ, (∀ i ∈ F, g i = 0) →
      1 - ε ≤ μ.real {x | f x = f (flip g x)} := by
  obtain ⟨U,ho,⟨z,hz⟩,b⟩ := Small.open_piece flip flip_cont.measurable flip_mp f mf k mk h he
  obtain ⟨F,hF⟩ := flip_neighborhood U z ho hz
  refine ⟨F, fun g hp => (b _ (flip_mp g).measurable (Small.flip_shift g) (Small.flip_comp g)
    ⟨z,hz,hF _ ?_⟩).le⟩
  intro i hi
  change z i ^^^ g i = z i
  rw [hp i hi,Nat.xor_zero]

end InvariantsUniversality.RowCore
