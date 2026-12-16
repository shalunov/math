module

public import RatePlan
public import RateGrid

@[expose] public section

/-! An explicitly executable component-repair channel retaining the
operation count, traffic bound and Kraus data. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
open Physical Program
variable {L A H : Type} [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A]
  [Fintype H] [DecidableEq H] [Zero H]

lemma common_loss {W : A → Op H} {v : H → ℂ} (hw : ∀ i j, W i j 0 = v j)
    (ρ : Op (A → H)) : marginalLoss W ρ = defects v ρ := by
  simp only [marginalLoss,defects,reset_is_projector,hw,act_gate,site,prob];rfl

lemma common_joint {W : A → Op H} {v : H → ℂ} (hw : ∀ i j, W i j 0 = v j)
    (ρ : Op (A → H)) : 1 - joint W ρ = loss v ρ := by
  unfold loss
  congr 1
  rw [joint,prob]
  congr 1
  simp only [productTarget,hw,pure,Matrix.trace,diag_apply,mul_apply,of_apply,repeated]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

variable {D : L → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]

structure Service (D : L → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Zero (D i)]
    (v : Product D → ℂ) (A : Type) [Fintype A] [DecidableEq A] where
  d : ℕ
  slots : ℕ
  capacity : ∀ p, Fintype.card (D p) ≤ 2^d
  F : Ops (A → Product D)
  W : A → Op (Product D)
  unit : ∀ i, (W i)ᴴ * W i = 1
  target : ∀ i j, W i j 0 = v j
  executable : Circuit W (Fintype.card L) d slots F.run

theorem service_exists (d : ℕ) (hd : ∀ p, Fintype.card (D p) ≤ 2^d)
    {v : Product D → ℂ} (hv : UnitVec v) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
    ∃ P : Service D v A, (P.slots:ℝ) ≤ δ * Fintype.card A ∧
      ∀ ρ : Op (A → Product D), State ρ → defects v ρ ≤ ε * Fintype.card A →
      loss v (P.F.run ρ) ≤ δ := by
  obtain ⟨k,hk⟩ := universal_cost (Fintype.card L) d δ hδ
  refine ⟨δ / (4*4^k),by positivity,?_⟩
  intro A _ _ _
  obtain ⟨U,hu,h0⟩ := basis_from_vector (v:=v) hv
  let W : A → Op (Product D) := fun _ => U
  have hW : ∀ i, (W i)ᴴ*W i=1 := fun _ => hu
  have hw : ∀ i j, W i j 0=v j := fun _ => h0
  obtain ⟨n,P,hP,hc,hf⟩ := universal_repair A (Product D) k
  have he : Circuit W (Fintype.card L) d (fees (Fintype.card L) d*n)
      (decodedOps hW P).run := by
    rw [decoded_run];exact compile_plan hW d (Fintype.card L) hP
  refine ⟨⟨d,_,hd,decodedOps hW P,W,hW,hw,he⟩,?_,?_⟩
  · change ((fees (Fintype.card L) d*n:ℕ):ℝ) ≤ _
    have ha : fees (Fintype.card L) d*n * 2^k ≤ fees (Fintype.card L) d * (24*(k+2)*Fintype.card A) :=
      by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k by positivity)
    rw [← mul_div_assoc] at hk
    calc
      _ ≤ (fees (Fintype.card L) d:ℝ)*(24*((k:ℝ)+2)*Fintype.card A) := by exact_mod_cast ha
      _ = (fees (Fintype.card L) d:ℝ)*(24*((k:ℝ)+2))*Fintype.card A := by ring
      _ ≤ (δ*2^k)*Fintype.card A :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hk).le (by positivity)
      _ = _ := by ring
  · intro ρ hs hd'
    have hz := hf (encode W ρ) (encoded_pos hs.1.posSemidef)
      ((encoded_trace hW ρ).trans (trace_re hs))
    have h : Fintype.card A * loss v ((decodedOps hW P).run ρ) ≤ 4*(4:ℝ)^k * defects v ρ := by
      rw [decoded_run,← common_joint hw,joint_formula,applyPlan,enc_dec hW,← common_loss hw,
        ← total_loss_eq hW ρ (trace_re hs)]
      exact hz
    have hm : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ hm
    refine h.trans ((mul_le_mul_of_nonneg_left hd' (by positivity)).trans ?_)
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]

#print axioms service_exists
end Marginal.Seed
end
