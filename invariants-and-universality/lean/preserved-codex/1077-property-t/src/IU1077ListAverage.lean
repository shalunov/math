import IU1077LinkCounts
import IU1077Transport
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function
variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : G →* V ≃ₗᵢ[ℝ] V)

def total (l : List G) (v : V) := (l.map fun g => ρ g v).sum
def avg (l : List G) (v : V) := (l.length : ℝ)⁻¹ • total ρ l v
def Fixed (l : List G) (v : V) := ∀ g ∈ l, ρ g v = v

@[simp] theorem act_mul (g h : G) (v : V) : ρ (g*h) v = ρ g (ρ h v) := by
  rw [map_mul]; rfl
@[simp] theorem act_one (v : V) : ρ 1 v = v := by rw [map_one]; rfl

theorem fixed_pow {g : G} {v : V} (h : ρ g v = v) (n : ℕ) : ρ (g^n) v = v := by
  induction n with
  | zero => simp
  | succ i ih => rw [pow_succ,act_mul,h,ih]

theorem total_append (l k : List G) (v : V) :
    total ρ (l++k) v = total ρ l v + total ρ k v := by simp [total]

theorem total_copies (n : ℕ) (l : List G) (v : V) :
    total ρ (copies n l) v = (n : ℝ) • total ρ l v := by
  simp [total,copies,List.map_flatten,List.sum_flatten,List.sum_replicate]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

theorem total_cross (l k : List G) (v : V) :
    total ρ (cross (· * ·) l k) v = total ρ l (total ρ k v) := by
  induction l with
  | nil => simp [total,cross]
  | cons g l ih =>
    rw [cross,List.flatMap_cons,total_append]
    rw [cross] at ih
    rw [ih]
    simp [total,map_list_sum,List.map_map,comp_def]

theorem total_perm {l k : List G} (he : l.Perm k) (v : V) :
    total ρ l v = total ρ k v := (he.map _).sum_eq

theorem total_left (l : List G) (g : G) (v : V) :
    ρ g (total ρ l v) = total ρ (l.map (g * ·)) v := by
  simp [total,map_list_sum,List.map_map,comp_def]
theorem total_sub (l : List G) (u v : V) :
    total ρ l (u-v) = total ρ l u - total ρ l v := by
  induction l with
  | nil => simp [total]
  | cons g l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    rw [ih,map_sub]
    abel

theorem against_fixed (l : List G) (v w : V) (hw : Fixed ρ l w) :
    ⟪total ρ l v,w⟫ = (l.length:ℝ) * ⟪v,w⟫ := by
  induction l with
  | nil => simp [total]
  | cons g l ih =>
    have h := (ρ g).inner_map_map v w
    rw [hw g (by simp)] at h
    specialize ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    unfold total at *
    rw [List.map_cons,List.sum_cons,inner_add_left,ih,h,List.length_cons,Nat.cast_succ]
    ring

theorem avg_orth {l : List G} (hl : 0 < l.length) (v w : V) (hw : Fixed ρ l w) :
    ⟪avg ρ l v,w⟫ = ⟪v,w⟫ := by
  rw [avg,real_inner_smul_left,against_fixed ρ l v w hw,inv_mul_cancel_left₀]
  exact_mod_cast hl.ne'

theorem avg_left {l : List G} {g : G} (h : (l.map (g * ·)).Perm l) (v : V) :
    ρ g (avg ρ l v) = avg ρ l v := by
  rw [avg,map_smul,total_left,total_perm ρ h]

theorem avg_move {l : List G} (h : 0 < l.length) (v : V) (d : ℝ)
    (hd : ∀ g ∈ l, ‖ρ g v-v‖ ≤ d) : ‖avg ρ l v-v‖ ≤ d := by
  have hb (k : List G) (hk : ∀ g ∈ k, ‖ρ g v-v‖ ≤ d) :
      ‖total ρ k v - (k.length:ℝ) • v‖ ≤ (k.length:ℝ) * d := by
    induction k with
    | nil => simp [total]
    | cons g s ih =>
      specialize ih (fun a ha => hk a (List.mem_cons_of_mem _ ha))
      have hg := hk g (by simp)
      have eq : total ρ (g::s) v = ρ g v + total ρ s v := by simp [total]
      rw [eq,List.length_cons,Nat.cast_succ,add_smul,one_smul,add_comm ((s.length:ℝ) • v),
        add_sub_add_comm,add_mul,one_mul,add_comm _ d]
      exact (norm_add_le _ _).trans (add_le_add hg ih)
  have hn : 0 < (l.length:ℝ) := by exact_mod_cast h
  have he : avg ρ l v - v = (l.length:ℝ)⁻¹ • (total ρ l v - (l.length:ℝ) • v) := by
    rw [avg,smul_sub,inv_smul_smul₀ hn.ne']
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  exact (mul_le_mul_of_nonneg_left (hb l hd) (inv_nonneg.mpr hn.le)).trans
    (by rw [inv_mul_cancel_left₀ hn.ne'])

end
end IU1077.Cap
