module

public import BellTensor
public import BellTrace
public import BellBranch
public import SeedUniform

@[expose] public section

/-! Positive-rate entanglement distillation without an external coding
theorem. From 96k independent pairs with overlap ≥ 0.999, produce 32k
pairs jointly within (3/4)^k in operational trace distance. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Hash
open Marginal.Seed
variable {D : Type} [Fintype D] [DecidableEq D]

def distill (C : Code D) (ρ : Op Two) : Op (Pair D) :=
  Matrix.of (process C (rawInput ρ))

def result (C : Code D) (a : Raw D → Label) :=
  density (remainingX C (Prod.fst ∘ a)) (remainingY C (Prod.snd ∘ a))

lemma output_mixture (C : Code D) {ρ : Op Two} (hs : State ρ) :
    distill C ρ = ∑ a, weight (law ρ) a • result C a := by
  have eq : (rawInput ρ : Table (Pair (Raw D))) = ∑ l : Raw D → Label,
      (weight (law ρ) l : ℂ) • projector (Prod.fst ∘ l) (Prod.snd ∘ l) := by
    funext a b
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact raw_decomposition hs a b
  unfold distill
  rw [eq,map_sum]
  ext a b
  simp only [Matrix.sum_apply,of_apply,Finset.sum_apply,map_smul,Pi.smul_apply,
    process_projector,relay_exact,result,density,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem distill_correct {k : ℕ} {C : Code D} (hw : Works C k)
    (hd : Fintype.card D = 32*k) {ρ : Op Two} (hs : State ρ)
    (hρ : 999/1000 ≤ prob ρ Bell) :
    State (distill C ρ) ∧ close (distill C ρ) (density 0 0) ((3/4:ℝ)^k) := by
  rw [output_mixture C hs]
  have hp (l : Label) : 0 ≤ law ρ l := prob_nonneg hs.1 (phi_psd l)
  have ht := law_mass hs
  have ha (a : Raw D → Label) : 0 ≤ weight (law ρ) a := prod_nonneg fun i _ => hp _
  have hz (a : Raw D → Label) : State (result C a) := density_state _ _
  have hi : Fintype.card (Raw D) = 96*k := by
    simp only [Raw,Aux,Fintype.card_sum,hd]; omega
  refine ⟨mixture_state _ _ ha (mass _ ht) hz,
    mixture_close _ _ ha (mass _ ht) hz (density_state _ _) (fun a => count a ≤ k) ?_
    (tail _ hi hp ht (by rw [law,target_phi];exact hρ))⟩
  intro a h
  have h1 := (count_proj Prod.fst rfl a).trans h
  have h2 := (count_proj Prod.snd rfl a).trans h
  rw [result,remainingX,remainingY,hw.1 _ h1,hw.2 _ h2,word_double,word_double]

/-- A fixed finite number R of source copies per noisy input Bell pair;
all 96 k attempts use disjoint R-blocks of these copies. -/
theorem uniform_network {L : Type} [Fintype L] [DecidableEq L] {U : L → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (v : Product U → ℂ) (h : Genuine v) :
    (∀ i j, Relation.ReflTransGen (Edge v) i j) ∧
    ∃ R : ℕ, ∃ δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ i j, Edge v i j → ∃ M : Try U,
        ∀ k : ℕ, 0 < k → ∃ C : Code (Fin (32*k)),
          ∀ ρ, State ρ → close ρ (Seed.pure v) δ →
            let out := distill C (restart (substate (kernel M i j) ρ) R)
            State out ∧ close out (density 0 0) ((3/4:ℝ)^k) := by
  obtain ⟨hconn,R,δ,hR,hδ,hf⟩ := uniform_raw_bells v h
  refine ⟨hconn,R,δ,hR,hδ,?_⟩
  intro i j e
  obtain ⟨M,hm⟩ := hf i j e
  refine ⟨M,?_⟩
  intro k hk
  obtain ⟨C,hc⟩ := code_exists hk (Fintype.card_fin (32*k))
  refine ⟨C,?_⟩
  intro ρ hs he
  exact distill_correct hc (Fintype.card_fin _) (hm ρ hs he).1 (hm ρ hs he).2

#print axioms distill_correct
#print axioms uniform_network
end Marginal.Hash
end
