module
public import HornPower14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo.Corner14.Horn

abbrev Field := ℕ → ℕ → ℝ
def U (d k : ℕ) (F : Field) : Field := fun i j =>
  ((d:ℝ)*(i+j)-k)*F i j + d*F (i+1) j + d*F i (j+1)
def V (d l : ℕ) (F : Field) : Field := fun i j =>
  ((d:ℝ)*j-l)*F i j + d*F i (j+1)

def horizontal (d : ℕ) : ℕ → Field → Field
  | 0,F => F
  | k+1,F => horizontal d k (U d k F)
def vertical (d : ℕ) : ℕ → Field → Field
  | 0,F => F
  | l+1,F => vertical d l (V d l F)

theorem uv_commute (d k l : ℕ) (F : Field) : U d k (V d l F) = V d l (U d k F) := by
  funext i j
  simp [U,V]
  ring

theorem u_vertical (d k l : ℕ) (F : Field) : U d k (vertical d l F) = vertical d l (U d k F) := by
  induction l generalizing F with
  | zero => rfl
  | succ l ih => simp only [vertical,ih,uv_commute]

theorem u_shift (d k : ℕ) (F : Field) : U d k F = fun i j => U d 0 F i j - k*F i j := by
  funext i j
  simp [U]
  ring

theorem v_shift (d k : ℕ) (F : Field) : V d k F = fun i j => V d 0 F i j - k*F i j := by
  funext i j
  simp [V]
  ring

/-- A linear form with finite support in the nonnegative mixed orders. -/
abbrev Coef := List (ℕ × ℕ × ℝ)
def eval (L : Coef) (F : Field) := total L (fun s => s.2.2 * F s.1 s.2.1)
def us (d k : ℕ) (s : ℕ × ℕ × ℝ) : Coef :=
  [(s.1,s.2.1,s.2.2*((d:ℝ)*(s.1+s.2.1)-k)),(s.1+1,s.2.1,s.2.2*d),(s.1,s.2.1+1,s.2.2*d)]
def vs (d l : ℕ) (s : ℕ × ℕ × ℝ) : Coef :=
  [(s.1,s.2.1,s.2.2*((d:ℝ)*s.2.1-l)),(s.1,s.2.1+1,s.2.2*d)]

theorem evalU (d k : ℕ) (L : Coef) (F : Field) : eval L (U d k F) = eval (L.flatMap (us d k)) F := by
  simp only [eval,total_flat]
  apply total_congr
  intro a _
  simp [U,us,total]
  ring
theorem evalV (d l : ℕ) (L : Coef) (F : Field) : eval L (V d l F) = eval (L.flatMap (vs d l)) F := by
  simp only [eval,total_flat]
  apply total_congr
  intro a _
  simp [V,vs,total]
  ring

def hs (d : ℕ) : ℕ → Coef
  | 0 => [(0,0,1)]
  | k+1 => (hs d k).flatMap (us d k)
def allTerms (d k : ℕ) : ℕ → Coef
  | 0 => hs d k
  | l+1 => (allTerms d k l).flatMap (vs d l)

theorem evalH (d k : ℕ) (F : Field) :
    horizontal d k F 0 0 = eval (hs d k) F := by
  induction k generalizing F with
  | zero => simp [horizontal,hs,eval,total]
  | succ k ih => rw [horizontal,ih,evalU,hs]

theorem evalHV (d k l : ℕ) (F : Field) :
    horizontal d k (vertical d l F) 0 0 = eval (allTerms d k l) F := by
  induction l generalizing F with
  | zero => exact evalH d k F
  | succ l ih => rw [vertical,ih,evalV,allTerms]

theorem supportH {d k : ℕ} {s} (h : s ∈ hs d k) :
    s.1 + s.2.1 ≤ k ∧ (s.2.2 = 0 ∨ k = 0 ∨ 0 < s.1+s.2.1) := by
  induction k generalizing s with
  | zero => simp only [hs,List.mem_singleton] at h; subst s; simp
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    have H := ih hb
    simp only [us,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp only
    · refine ⟨by omega,?_⟩
      by_cases h' : 0 < b.1+b.2.1
      · exact .inr (.inr h')
      have h1 : b.1 = 0 := by omega
      have h2 : b.2.1 = 0 := by omega
      rcases H.2 with h|h|h
      · simp [h]
      · simp [h,h1,h2]
      omega
    · exact ⟨by omega,.inr (.inr (by omega))⟩
    · exact ⟨by omega,.inr (.inr (by omega))⟩

theorem support {d k l : ℕ} {s} (h : s ∈ allTerms d k l) :
    s.1 ≤ k ∧ s.2.1 ≤ k+l ∧
    (s.2.2 = 0 ∨ l = 0 ∨ 0 < s.2.1) ∧
    (s.2.2 = 0 ∨ k+l = 0 ∨ 0 < s.1+s.2.1) := by
  induction l generalizing s with
  | zero =>
    have H := supportH h
    exact ⟨by omega,by omega,.inr (.inl rfl),by simpa using H.2⟩
  | succ l ih =>
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    obtain ⟨h1,h2,h3,h4⟩ := ih hb
    simp only [vs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only
    · refine ⟨h1,by omega,?_,?_⟩
      · by_cases hb' : b.2.1 = 0
        · rcases h3 with e|e|e <;> simp_all
        exact .inr (.inr (Nat.pos_of_ne_zero hb'))
      · by_cases hb' : b.1+b.2.1 = 0
        · have hj : b.2.1 = 0 := by omega
          rcases h3 with e|e|e <;> simp_all
        exact .inr (.inr (Nat.pos_of_ne_zero hb'))
    · exact ⟨h1,by omega,.inr (.inr (by omega)),.inr (.inr (by omega))⟩

end EAC.ResultI.Count.HP.Geo.Corner14.Horn
end
