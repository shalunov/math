module

public import Resource

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

def Missing (G : Graph I) (i j : I) := i ≠ j ∧ ¬ G.knows i j

lemma Missing.symm (h : Missing G i j) : Missing G j i :=
  ⟨h.1.symm, fun hh => h.2 (G.symm _ _ hh)⟩

def Near (G : Graph I) (i j : I) := ∃ c : ℝ, 0 ≤ c ∧
  ∀ R : ℝ, ∀ h : Resource G R, h.val {i,j} ≤ 1 + c * (R - 2)

namespace Near

lemma refl (G : Graph I) (i : I) : Near G i i := by
  exact ⟨0,le_rfl,fun _ h => by simp [h.singleton]⟩

lemma symm (hi : Near G i j) : Near G j i := by
  obtain ⟨c,hc,hj⟩ := hi
  exact ⟨c,hc,fun R h => by rw [pair_comm]; exact hj R h⟩

lemma trans (hi : Near G i j) (hj : Near G j k) : Near G i k := by
  obtain ⟨a,ha,hi⟩ := hi
  obtain ⟨b,hb,hj⟩ := hj
  refine ⟨a+b,add_nonneg ha hb,fun R h => ?_⟩
  have hm := h.slide i (show ({j} : Finset I) ⊆ {j,k} by simp)
  have hn := h.mono (show ({i,k} : Finset I) ⊆ insert i {j,k} by simp)
  rw [h.singleton] at hm
  linarith [hi R h,hj R h]

lemma fork (hi : Missing G j i) (hk : Missing G j k) : Near G i k := by
  refine ⟨1,zero_le_one,fun R h => ?_⟩
  have hu := h.cost (insert j {i,k})
  have he : ∀ l ∈ ({i,k} : Finset I), ¬ G.knows j l := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hi.2
    · exact hk.2
  rw [h.isolated (by simp [hi.1,hk.1]) he] at hu
  linarith

def cls (G : Graph I) (i : I) : Set I := {j | Near G i j}

lemma same (h : Near G i j) : cls G i = cls G j := by
  ext k
  exact ⟨fun t => h.symm.trans t,fun t => h.trans t⟩

lemma apart [Fintype I] (hG : ∀ ε : ℝ, 0 < ε →
    ∃ t ℓ : ℕ, 0 < t ∧ Binary G t ℓ ∧ (ℓ:ℝ)/t < 2+ε)
    (h : Missing G i j) : cls G i ≠ cls G j := by
  intro he
  have hij : Near G i j := show j ∈ cls G i by rw [he]; exact Near.refl G j
  obtain ⟨c,hc,hij⟩ := hij
  obtain ⟨t,ℓ,ht,hC,hℓ⟩ := hG (1/(c+1)) (by positivity)
  obtain ⟨r⟩ := polymatroid ht hC
  have hr := hij _ r
  rw [r.pair h.1 h.2] at hr
  have hp := r.cost {i,j}
  rw [r.pair h.1 h.2] at hp
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)] at hℓ
  linarith

end Near
end Index
