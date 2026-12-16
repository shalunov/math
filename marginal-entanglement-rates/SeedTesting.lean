module

public import SeedSelect
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Operational trace-distance control: the probability difference for
every binary effect. Both the success flag and the joint good-and-success
effect are tested; no independence assumption on a single copy is needed. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed

abbrev Op (X : Type) := Matrix X X ℂ
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def prob (ρ : Op X) (E : Op X) : ℝ := (Matrix.trace (ρ * E)).re
def close (ρ σ : Op X) (ε : ℝ) := ∀ E : Op X, 0 ≤ E → E ≤ 1 → |prob ρ E - prob σ E| ≤ ε
def pure (v : X → ℂ) : Op X := Matrix.of fun a b => v a * star (v b)
def substate (K : Matrix Y X ℂ) (ρ : Op X) := K * ρ * Kᴴ

lemma sandwich_pure (K : Matrix Y X ℂ) (v : X → ℂ) :
    substate K (pure v) = pure (K.mulVec v) := by
  ext a b
  simp only [substate,pure,of_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,
    star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

lemma mass_relation (K : Matrix Y X ℂ) (ρ : Op X) (E : Op Y) :
    prob (substate K ρ) E = prob ρ (Kᴴ * E * K) := by
  rw [prob,prob,substate]
  congr 1
  rw [Matrix.mul_assoc K ρ Kᴴ,Matrix.mul_assoc K (ρ*Kᴴ) E,Matrix.trace_mul_comm K]
  simp only [Matrix.mul_assoc]

lemma mass_close {K : Matrix Y X ℂ} (hk : Kᴴ*K ≤ 1)
    {ρ σ : Op X} {ε : ℝ} (h : close ρ σ ε) : close (substate K ρ) (substate K σ) ε := by
  intro E he hb
  rw [mass_relation,mass_relation]
  exact h _ ((Matrix.nonneg_iff_posSemidef.mp he).conjTranspose_mul_mul_same K).nonneg
    (pull_bound hk hb)

lemma p_identity (ρ : Op X) : prob ρ 1 = (Matrix.trace ρ).re := by rw [prob,mul_one]

def Bell : Op Two := (1/2:ℂ) • pure (pair 1)

lemma pass_pair (r : ℂ) : pure (pair r) * Bell = pure (pair r) := by
  ext a b
  obtain ⟨x,y⟩ := a
  obtain ⟨i,j⟩ := b
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp [Bell,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,pure,pair] <;> ring

lemma Bell_herm : Bellᴴ = Bell := by
  ext a b
  by_cases ha : a.1 = a.2 <;> by_cases hb : b.1 = b.2 <;> simp [Bell,pure,pair,ha,hb]

lemma Bell_idem : Bell * Bell = Bell := by
  calc
    _ = (1/2:ℂ) • (pure (pair 1) * Bell) := by exact Matrix.smul_mul _ _ _
    _ = _ := by rw [pass_pair];rfl

lemma Bell_valid : 0 ≤ Bell ∧ Bell ≤ 1 := by
  have h := (posSemidef_conjTranspose_mul_self Bell).nonneg
  rw [Bell_herm,Bell_idem] at h
  exact ⟨h,projector_subunit Bell_herm Bell_idem⟩

lemma mass_pair (r : ℂ) : (Matrix.trace (pure (pair r))).re = 2*Complex.normSq r := by
  simp [Matrix.trace,Matrix.diag_apply,pure,pair,Fintype.sum_prod_type,Fintype.sum_bool,
    Complex.mul_conj,Complex.normSq_apply,Complex.mul_re]
  ring

lemma perfect (K : Matrix Two X ℂ) (v : X → ℂ) (r : ℂ)
    (h : K.mulVec v = pair r) :
    prob (substate K (pure v)) 1 = 2*Complex.normSq r ∧
    prob (substate K (pure v)) Bell = 2*Complex.normSq r := by
  rw [sandwich_pure,h,p_identity,mass_pair,prob,pass_pair,mass_pair]
  exact ⟨rfl,rfl⟩

lemma quality {η p q f ε : ℝ} (hp : 0 < p) (hη : 0 < η) (h₁ : η ≤ 1)
    (he : ε ≤ η * p / 4) (hq : |q-p| ≤ ε) (hf : |f-p| ≤ ε) :
    p/2 ≤ q ∧ (1-η)*q ≤ f := by
  obtain ⟨hq1,hq2⟩ := abs_le.mp hq
  have hf1 := (abs_le.mp hf).1
  have h : p/2 ≤ q := by nlinarith
  exact ⟨h,by nlinarith⟩

variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
    [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]

/-- The same single-copy local filter works uniformly near each target.
The Bell lower bound is unnormalized: its right side includes success. -/
theorem robust_filter {v : Product D → ℂ} {i j : L} (e : Edge v i j)
    (η : ℝ) (hη : 0 < η) (h₁ : η ≤ 1) :
    ∃ (M : Try D) (p ε : ℝ), 0 < p ∧ 0 < ε ∧
      (kernel M i j)ᴴ*kernel M i j ≤ 1 ∧
      ∀ ρ, close ρ (pure v) ε →
        p ≤ prob (substate (kernel M i j) ρ) 1 ∧
        (1-η)*prob (substate (kernel M i j) ρ) 1 ≤ prob (substate (kernel M i j) ρ) Bell := by
  obtain ⟨M,r,hr,hk,h⟩ := marked_filter e
  let p := 2*Complex.normSq r
  have hp : 0 < p := by
    have := Complex.normSq_pos.mpr hr
    unfold p; positivity
  refine ⟨M,p/2,η*p/4,by positivity,by positivity,hk,?_⟩
  intro ρ hρ
  have ha := mass_close hk hρ
  have hq := ha 1 zero_le_one le_rfl
  have hf := ha Bell Bell_valid.1 Bell_valid.2
  obtain ⟨h1,h2⟩ := perfect _ _ _ h
  rw [h1] at hq
  rw [h2] at hf
  exact quality hp hη h₁ le_rfl hq hf

#print axioms robust_filter
end Marginal.Seed
end
