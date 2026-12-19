module
public import Cotangent10
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Path
namespace Forms
variable {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}

def bracket (D δ : Test K) : Test K :=
  Derivation.mk'
    { toFun := fun x => D (δ x) - δ (D x)
      map_add' := fun x y => by simp only [map_add]; abel
      map_smul' := fun c x => by simp only [Derivation.map_smul,smul_sub,RingHom.id_apply] }
    (fun x y => by
      change D (δ (x*y)) - δ (D (x*y)) = x * (D (δ y) - δ (D y)) + y * (D (δ x) - δ (D x))
      simp only [Derivation.leibniz,smul_eq_mul,map_add]
      ring)

def omega (w y : K) : FormsOn K := fun δ => δ y / y - δ w

theorem horizontal {w y : K} {D : Test K} (hy : y ≠ 0) (hd : D y = y * D w) (δ : Test K) :
    D (omega w y δ) = omega w y (bracket D δ) := by
  change D (δ y / y - δ w) = (D (δ y) - δ (D y)) / y - (D (δ w) - δ (D w))
  rw [map_sub,Derivation.leibniz_div,hd,Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

def relation (v : Fin n → FormsOn K) (c : Fin n → K) :=
  ∀ δ : Test K, ∑ i, c i * v i δ = 0

theorem relation.diff {D : Test K} {v : Fin n → FormsOn K} {c : Fin n → K}
    (h : relation v c) (hv : ∀ i δ, D (v i δ) = v i (bracket D δ)) :
    relation v (fun i => D (c i)) := by
  intro δ
  have he := congrArg D (h δ)
  simp only [map_sum,Derivation.leibniz,hv,smul_eq_mul,Finset.sum_add_distrib,h (bracket D δ),
    map_zero,zero_add] at he
  exact (Finset.sum_congr rfl (fun i _ => mul_comm (D (c i)) _)).trans he

open scoped Classical
def supp (c : Fin n → K) := Finset.univ.filter (fun i => c i ≠ 0)
theorem minimal_relation {D : Test K} {v : Fin n → FormsOn K}
    (h : ¬LinearIndependent K v) (hv : ∀ i δ, D (v i δ) = v i (bracket D δ)) :
    ∃ c : Fin n → K, relation v c ∧ (∃ i, c i ≠ 0) ∧ ∀ i, D (c i) = 0 := by
  classical
  obtain ⟨c,hc,hn⟩ := Fintype.not_linearIndependent_iff.mp h
  have hex : ∃ m : ℕ, ∃ b : Fin n → K, relation v b ∧ (∃ j, b j ≠ 0) ∧ (supp b).card = m := by
    refine ⟨_,c,fun δ => ?_,hn,rfl⟩
    simpa [Finset.sum_apply] using congrFun hc δ
  obtain ⟨b,hb,⟨j,hj⟩,hm⟩ := Nat.find_spec hex
  let a := fun i => (b j)⁻¹ * b i
  have ha : relation v a := by
    intro δ
    simp only [a,mul_assoc,← Finset.mul_sum,hb δ,mul_zero]
  have ha' : a j = 1 := inv_mul_cancel₀ hj
  refine ⟨a,ha,⟨j,ha' ▸ one_ne_zero⟩,?_⟩
  by_contra! he
  have less : supp (fun i => D (a i)) ⊂ supp b := by
    refine ⟨?_,fun h => ?_⟩
    · intro i hi
      rw [supp,Finset.mem_filter] at hi ⊢
      exact ⟨hi.1,fun hb => hi.2 (by simp [a,hb])⟩
    have := h (show j ∈ supp b from Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    exact (Finset.mem_filter.mp this).2 (by change D (a j) = 0; rw [ha',Derivation.map_one_eq_zero])
  exact (Finset.card_lt_card less).not_ge (hm.le.trans
    (Nat.find_min' hex ⟨_,ha.diff hv,he,rfl⟩))
end Forms
end EAC.ResultI.Count.HP.Path
end
