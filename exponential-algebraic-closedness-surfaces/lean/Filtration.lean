module
public import Frontier
@[expose] public section
noncomputable section
open Set Module Submodule
namespace EAC.ResultI.Count
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable (t : A) (W : Submodule ℂ A)

def layer : ℕ → Submodule ℂ A
  | 0 => ⊥
  | n+1 => W ⊔ (layer n).map (LinearMap.mulLeft ℂ t)

theorem inc : Monotone (layer t W) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [layer]; exact bot_le
  | succ n ih =>
    conv_lhs => rw [layer]
    conv_rhs => rw [layer]
    exact sup_le_sup_left (map_mono ih) _

theorem times {x : A} {n : ℕ} (h : x ∈ layer t W n) :
    t*x ∈ layer t W (n+1) := by
  rw [layer]
  exact mem_sup_right (mem_map.mpr ⟨x,h,rfl⟩)

theorem finite_layer [FiniteDimensional ℂ W] (n : ℕ) : FiniteDimensional ℂ (layer t W n) := by
  induction n with
  | zero => rw [layer]; infer_instance
  | succ n ih => rw [layer]; infer_instance

theorem growth [FiniteDimensional ℂ W] (n d : ℕ) :
    finrank ℂ (layer t W (n+d)) ≤ finrank ℂ (layer t W n) + d*finrank ℂ W := by
  induction d with
  | zero => simp
  | succ d ih =>
    let U := layer t W (n+d)
    have : FiniteDimensional ℂ U := finite_layer t W _
    have hm := finrank_map_le (LinearMap.mulLeft ℂ t) U
    have hh := finrank_sup_add_finrank_inf_eq W (U.map (LinearMap.mulLeft ℂ t))
    rw [← Nat.add_assoc,layer,Nat.succ_mul]
    change finrank ℂ ↥(W ⊔ U.map (LinearMap.mulLeft ℂ t)) ≤ _
    change finrank ℂ U ≤ _ at ih
    omega

def unionSpace := ⨆ n, layer t W n

theorem big_iff {x : A} : x ∈ unionSpace t W ↔ ∃ n, x ∈ layer t W n :=
  mem_iSup_of_directed _ (inc t W).directed_le

theorem base_le : W ≤ unionSpace t W := by
  intro x hx
  exact (big_iff t W).mpr ⟨1,by rw [layer]; exact mem_sup_left hx⟩

theorem stable {r : A} (hr : r ∈ Algebra.adjoin ℂ ({t} : Set A)) :
    ∀ x ∈ unionSpace t W, r*x ∈ unionSpace t W := by
  induction hr using Algebra.adjoin_induction with
  | mem a ha =>
    rw [mem_singleton_iff] at ha
    subst a
    intro x hx
    obtain ⟨n,h⟩ := (big_iff t W).mp hx
    exact (big_iff t W).mpr ⟨_,times t W h⟩
  | algebraMap a =>
    intro x hx
    rw [← Algebra.smul_def]
    exact smul_mem _ _ hx
  | add a b _ _ ha hb =>
    intro x hx
    rw [add_mul]
    exact add_mem (ha x hx) (hb x hx)
  | mul a b _ _ ha hb =>
    intro x hx
    rw [mul_assoc]
    exact ha _ (hb _ hx)

theorem by_generators {I : Type} (b : I → A) (d : ℕ) (g : A)
    (h : ∀ i, g*b i ∈ layer t (span ℂ (range b)) d) :
    ∀ n, ∀ x ∈ layer t (span ℂ (range b)) n,
      g*x ∈ layer t (span ℂ (range b)) (n+d) := by
  let U := span ℂ (range b)
  have hb : U ≤ (layer t U d).comap (LinearMap.mulLeft ℂ g) :=
    span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [layer,mem_bot] at hx
    rw [hx,mul_zero]
    exact zero_mem _
  | succ n ih =>
    intro x hx
    rw [layer,mem_sup] at hx
    obtain ⟨a,ha,c,⟨y,hy,rfl⟩,rfl⟩ := hx
    rw [mul_add,LinearMap.mulLeft_apply,mul_left_comm g t,Nat.succ_add]
    exact add_mem (inc t U (by omega : d ≤ n+d+1) (show g*a ∈ layer t U d from hb ha))
      (times t U (ih y hy))

end EAC.ResultI.Count
end
