import IU1077ListAverage
import IU1077LinkWords
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function
variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : G →* V ≃ₗᵢ[ℝ] V)
def cyc (g : G) (n : ℕ) := (List.range n).map (g^·)
@[simp] theorem cyc_len (g : G) (n : ℕ) : (cyc g n).length = n := by simp [cyc]

theorem cyc_fixed {g : G} {n : ℕ} (h : g^n = 1) (v : V) :
    ρ g (total ρ (cyc g n) v) = total ρ (cyc g n) v := by
  have h' (k : ℕ) : ρ g (total ρ (cyc g k) v) + v = total ρ (cyc g k) v + ρ (g^k) v := by
    induction k with
    | zero => simp [cyc,total]
    | succ k ih =>
      have he : total ρ (cyc g (k+1)) v = total ρ (cyc g k) v + ρ (g^k) v := by
        simp [cyc,List.range_succ,total]
      rw [he,map_add,pow_succ',act_mul,add_right_comm,ih,add_assoc]
  exact add_right_cancel (by simpa only [h,act_one] using h' n :
    ρ g (total ρ (cyc g n) v) + v = total ρ (cyc g n) v + v)

theorem cyc_all {g : G} {w : V} (hw : ρ g w = w) (n : ℕ) : Fixed ρ (cyc g n) w := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact fixed_pow ρ hw i

theorem cyc_orth {g : G} {w : V} (hw : ρ g w = w) (n : ℕ) (v : V) :
    ⟪total ρ (cyc g n) v,w⟫ = (n:ℝ) * ⟪v,w⟫ := by
  rw [against_fixed ρ _ _ w (cyc_all ρ hw n),cyc_len]

theorem cyc_symm {g : G} {n : ℕ} (h : g^n = 1) (hn : 0 < n) (v w : V) :
    ⟪total ρ (cyc g n) v,w⟫ = ⟪v,total ρ (cyc g n) w⟫ := by
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne')
  rw [← cyc_orth ρ (cyc_fixed ρ h w) n v,real_inner_comm w _,
    ← cyc_orth ρ (cyc_fixed ρ h v) n w,real_inner_comm]

theorem cyc_sq {g : G} {n : ℕ} (h : g^n = 1) (v : V) :
    ‖total ρ (cyc g n) v‖^2 = (n:ℝ) * ⟪total ρ (cyc g n) v,v⟫ := by
  rw [← real_inner_self_eq_norm_sq,cyc_orth ρ (cyc_fixed ρ h v),real_inner_comm]

theorem total_cat {α : Type} (l : List α) (f : α → List G) (v : V) :
    total ρ (l.flatMap f) v = (l.map fun a => total ρ (f a) v).sum := by
  induction l with
  | nil => simp [total]
  | cons a l ih => rw [List.flatMap_cons,total_append,ih,List.map_cons,List.sum_cons]

theorem flat_symm {α : Type} (l : List α) (f : α → List G) (v w : V)
    (h : ∀ i ∈ l, ⟪total ρ (f i) v,w⟫ = ⟪v,total ρ (f i) w⟫) :
    ⟪total ρ (l.flatMap f) v,w⟫ = ⟪v,total ρ (l.flatMap f) w⟫ := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.flatMap_cons,total_append,total_append,inner_add_left,inner_add_right,
      h a (by simp),ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem invol_symm {g : G} (hg : g^2 = 1) (v w : V) :
    ⟪ρ g v,w⟫ = ⟪v,ρ g w⟫ := by
  have h := (ρ g).inner_map_map v (ρ g w)
  rwa [← act_mul,← pow_two,hg,act_one] at h

theorem total_symm {α : Type} (l : List α) (f : α → G)
    (h : ∀ i, f i ^ 2 = 1) (v w : V) :
    ⟪total ρ (l.map f) v,w⟫ = ⟪v,total ρ (l.map f) w⟫ := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,inner_add_left,inner_add_right,ih,invol_symm ρ (h a)]

end
end IU1077.Cap
