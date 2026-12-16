module

public import SeedState
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! One fixed-length block suffices uniformly near a genuine pure state,
simultaneously for a connected graph of edges. The protocol is independent
of the actual neighboring density matrix. All failures are included. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L] {D : L → Type}
    [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]

def Reliable (v : Product D → ℂ) (i j : L) (R : ℕ) (δ : ℝ) (M : Try D) :=
  ∀ ρ, State ρ → close ρ (pure v) δ →
    State (restart (substate (kernel M i j) ρ) R) ∧
    999/1000 ≤ prob (restart (substate (kernel M i j) ρ) R) Bell

lemma reliable_on_edge {v : Product D → ℂ} {i j : L} (e : Edge v i j) :
    ∃ (M : Try D) (r : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ R ≥ r, ∀ δ ≤ ε, Reliable v i j R δ M := by
  obtain ⟨M,p,ε,hp,hε,hk,h⟩ := robust_filter e (1/2000) (by norm_num) (by norm_num)
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/2000 by norm_num)
    (show 1-p < 1 by linarith)
  refine ⟨M,r,ε,hε,?_⟩
  intro R hR δ hδ ρ hρ hd
  obtain ⟨hq,hf⟩ := h ρ (fun E a b => (hd E a b).trans hδ)
  have hs := substate_nonneg hρ (kernel M i j)
  have hb := substate_bound hρ hk
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr (hq.trans hb)
  refine ⟨restart_state _ hs hb R,?_⟩
  have hpow := pow_le_pow_of_le_one hp' (show 1-p ≤ 1 by linarith) hR
  have ht := restart_bound hs hp (by norm_num : (0:ℝ) < 1/2000) hq hb hf R
  linarith

lemma common_constants {A : Type} [Fintype A] (r : A → ℕ)
    (ε : A → ℝ) (hp : ∀ a, 0 < ε a) :
    ∃ R : ℕ, ∃ δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ a, r a ≤ R ∧ δ ≤ ε a := by
  classical
  suffices h : ∀ S : Finset A, ∃ R : ℕ, ∃ δ : ℝ, 0 < R ∧ 0 < δ ∧
      ∀ a ∈ S, r a ≤ R ∧ δ ≤ ε a by
    obtain ⟨R,δ,hR,hδ,hs⟩ := h univ
    exact ⟨R,δ,hR,hδ,fun a => hs a (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,by norm_num,by norm_num,by simp⟩
  | @insert a T ha ih =>
    obtain ⟨R,δ,hR,hδ,h⟩ := ih
    refine ⟨max R (r a),min δ (ε a),hR.trans_le (le_max_left ..),lt_min hδ (hp a),?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|hb'
    · exact ⟨le_max_right ..,min_le_right ..⟩
    · exact ⟨(h b hb').1.trans (le_max_left ..),(min_le_left ..).trans (h b hb').2⟩

theorem uniform_raw_bells (v : Product D → ℂ) (h : Genuine v) :
    (∀ i j, Relation.ReflTransGen (Edge v) i j) ∧
    ∃ R : ℕ, ∃ δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ i j, Edge v i j → ∃ M, Reliable v i j R δ M := by
  classical
  refine ⟨connected v h,?_⟩
  let A := {e : L × L // Edge v e.1 e.2}
  choose M r ε hp he using (fun a : A => reliable_on_edge a.property)
  obtain ⟨R,δ,hR,hδ,hs⟩ := common_constants r ε hp
  refine ⟨R,δ,hR,hδ,?_⟩
  intro i j e
  let a : A := ⟨(i,j),e⟩
  exact ⟨M a,he a R (hs a).1 δ (hs a).2⟩

#print axioms uniform_raw_bells
end Marginal.Seed
end
