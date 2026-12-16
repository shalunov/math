module

public import RepairCommunicate
public import RepairBasis

@[expose] public section


/-! Public statement of the sparse-repair subroutine: arbitrary normalized
target vectors and an arbitrary joint density operator. Every address is
realized by shared-control local basis permutations and one site round trip. -/
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Physical
open Routing
variable {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)] [∀ p, Zero (D p)]
variable {S : Finset A}

def loadOracle (W : A → Matrix (Lab D) (Lab D) ℂ) :
    Option S → Matrix (Lab D) (Lab D) ℂ
  | none => 1
  | some i => test (W i.val)

def postselect (W : A → Matrix (Lab D) (Lab D) ℂ) (h : Lab D) :
    Option S → Matrix (Lab D) (Lab D) ℂ
  | none => if h=0 then 1 else 0
  | some i => resetGate (W i.val) h

lemma load_oracle_exact (W : A → Matrix (Lab D) (Lab D) ℂ) (a : Option S) (x y : A → Lab D) :
    loaded a (loadOracle W a) y x = oracle W a y x := by
  cases a with
  | none => simp [dummy_action,loadOracle,oracle,Matrix.one_apply]
  | some i => exact port_action i _ y x

lemma reset_exact (W : A → Matrix (Lab D) (Lab D) ℂ) (h : Lab D) (a : Option S) (x y : A → Lab D) :
    loaded a (postselect W h a) y x = overwrite W h a y x := by
  cases a with
  | none => by_cases he : h=0 <;> simp [dummy_action,postselect,overwrite,he,Matrix.one_apply]
  | some i => exact port_action i _ y x

lemma address_qubits (S : Finset A) :
    Fintype.card (Option S) ≤ 2^(2*level S.card+1) := by
  simpa using address_space S.card

def defectsSum (v : A → Lab D → ℂ) (ρ : Ensemble A D) : ℝ :=
  ∑ i : A, (1 - (Matrix.trace (ρ * gate i (pureProjector (v i)))).re)

def productOverlap (v : A → Lab D → ℂ) (ρ : Ensemble A D) : ℝ :=
  (∑ x, ∑ y, star (∏ i, v i (x i)) * ρ x y * ∏ i, v i (y i)).re

lemma express_loss {W : A → Matrix (Lab D) (Lab D) ℂ} {v : A → Lab D → ℂ}
    (hw : ∀ i j, W i j 0 = v i j) (ρ : Ensemble A D) :
    marginalLoss W ρ = defectsSum v ρ := by
  simp only [marginalLoss,defectsSum,reset_is_projector,hw]

lemma express_fidelity {W : A → Matrix (Lab D) (Lab D) ℂ} {v : A → Lab D → ℂ}
    (hw : ∀ i j, W i j 0 = v i j) (ρ : Ensemble A D) :
    joint W ρ = productOverlap v ρ := by
  simp only [productOverlap,joint,productTarget,hw]

/-- For every tolerance on worst-case communication and on joint
infidelity there is an average error threshold independent of block size.
Only the target and the block length determine the actual protocol. -/
theorem correlated_sparse_repair (d : ℕ) (hd : ∀ p, Fintype.card (D p) ≤ 2^d)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (v : A → Lab D → ℂ), (∀ i, ∑ j, star (v i j)*v i j = 1) →
    ∃ W : A → Matrix (Lab D) (Lab D) ℂ, (∀ i, (W i)ᴴ * W i = 1) ∧
      (∀ i j, W i j 0 = v i j) ∧
    ∃ P : Protocol D W d, (P.bits:ℝ) ≤ δ * Fintype.card A ∧
      ∀ ρ : Ensemble A D, ρ.PosSemidef → Matrix.trace ρ = 1 →
      defectsSum v ρ ≤ ε * Fintype.card A → 1 - productOverlap v (P.channel ρ) ≤ δ := by
  obtain ⟨ε,hε,h⟩ := sparse_repair d hd δ hδ
  refine ⟨ε,hε,?_⟩
  intro A _ _ _ v hv
  choose W hW hw using fun i => basis_from_vector (hv i)
  obtain ⟨P,hb,hf⟩ := h A W hW
  refine ⟨W,hW,hw,P,hb,?_⟩
  intro ρ hρ ht he
  rw [← express_fidelity hw]
  exact hf ρ hρ ht ((express_loss hw ρ).trans_le he)

#print axioms correlated_sparse_repair
#print axioms load_oracle_exact
#print axioms reset_exact
end Marginal.Physical
end
