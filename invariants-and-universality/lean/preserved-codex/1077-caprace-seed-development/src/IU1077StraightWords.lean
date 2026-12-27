import IU1077StraightGaps
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Ray Stack Route

def letter (k : Bool) := skewStep * jump k

def stride (k : Bool) : Route .a .a :=
  go .ab ⬝ change .b ⟨skewStep,skew_mem⟩ ⬝ back .ab ⬝ change .a ⟨jump k,jump_mem k⟩

theorem stride_weight (k) : weight (stride k) = letter k := by
  simp [stride,weight,letter]

theorem stride_effect (k g) (s : Record) :
    (walk (stride k) g s).val = advance (advance s.val (ab g)) (ba (g*skewStep)) := by
  simp only [stride,walk,weight,mul_one,one_mul,cross]
  rfl

def Last (s : Stack) (g : E) := Down s (ab g) ∧ Single s (ab g)
def Ready (s : Stack) (g : E) := s = root ∨ ∃ h k, g = h * jump k ∧ Last s h

theorem stride_last (s : Record) (g : E) (k : Bool) (h : Ready s.val g) :
    Last (walk (stride k) g s).val (g * skewStep) := by
  rw [stride_effect]
  have h₁ : Single (advance s.val (ab g)) (ba g) := by
    rcases h with h|⟨u,i,rfl,_,hs⟩
    · rw [h]; exact (first (ab g)).2
    exact (straight hs (far_a u i)).2
  obtain ⟨hu,hs⟩ := straight h₁ (far_b g)
  refine ⟨?_,hs⟩
  rw [hu.step]
  exact primary _ (ba (g*skewStep))

/-- Read from the tail, so removing the final factor is list induction. -/
def path : List Bool → Route .a .a
  | [] => stay .a
  | k::w => path w ⬝ stride k

def value (w) := weight (path w)
def record (w) := (walk (path w) 1 start).val
@[simp] theorem empty_weight : value [] = 1 := rfl
@[simp] theorem empty_record : record [] = root := rfl
@[simp] theorem add_weight (k w) : value (k::w) = value w * letter k := by
  rw [value,path,weight,stride_weight]; rfl

theorem next_last (k w) (h : Ready (record w) (value w)) :
    Last (record (k::w)) (value w * skewStep) := by
  rw [record,path,walk,one_mul]
  exact stride_last _ _ k h

theorem ready (w) : Ready (record w) (value w) := by
  induction w with
  | nil => exact .inl rfl
  | cons k w ih =>
    refine .inr ⟨_,k,?_,next_last k w ih⟩
    rw [add_weight,letter,mul_assoc]

theorem last (k w) : Last (record (k::w)) (value w * skewStep) :=
  next_last _ _ (ready w)

theorem same {w v} (h : value w = value v) : record w = record v :=
  congrArg Subtype.val (read_eq (p := path w) (q := path v) h)

theorem nonempty_word (k w) : value (k::w) ≠ 1 := by
  intro h
  have ht := (last k w).1
  rw [same (v := []) h,empty_record] at ht
  exact ht

theorem read_last {i j u v} (h : value (i::u) = value (j::v)) : i = j ∧ value u = value v := by
  have hp := (last i u).1
  rw [same h] at hp
  have he := ab.inj ((last j v).2 hp)
  rw [add_weight,add_weight,letter,letter,← mul_assoc,← mul_assoc,he] at h
  exact ⟨jump_inj (mul_left_cancel h),mul_right_cancel he⟩

theorem free_words : Injective value := by
  intro u
  induction u with
  | nil =>
    rintro (_|⟨k,w⟩) h
    · rfl
    exact (nonempty_word k w h.symm).elim
  | cons k w ih =>
    rintro (_|⟨j,v⟩) h
    · exact (nonempty_word k w h).elim
    exact congrArg₂ List.cons (read_last h).1 (ih (read_last h).2)
end Straight

end
end IU1077.Cap.Development
