import IU1077Comparison

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Presentation
noncomputable section
open Function Set Subgroup
variable {I : Type} (r : I → F₂)

/-- Relator index, sign, and the path word from the common basepoint. -/
structure Cell (I : Type) where
  idx : I
  pos : Bool
  path : F₂

abbrev Disk (I : Type) := List (Cell I)
def N := normalClosure (range r)
instance normalN : (N r).Normal := normalClosure_normal
abbrev J := F₂ ⧸ N r
abbrev π : F₂ →* J r := QuotientGroup.mk' _
theorem kernel : (π r).ker = N r := QuotientGroup.ker_mk' _

def Cell.word (c : Cell I) := c.path * (if c.pos then r c.idx else (r c.idx)⁻¹) * c.path⁻¹
def Cell.count (c : Cell I) : I →₀ ℤ := Finsupp.single c.idx (if c.pos then 1 else -1)
def boundary (w : Disk I) := (w.map (Cell.word r)).prod
def counts (w : Disk I) : I →₀ ℤ := (w.map Cell.count).sum
def turn (w : Disk I) : Disk I := w.reverse.map fun c => { c with pos := !c.pos }
def move (x : F₂) (w : Disk I) : Disk I := w.map fun c => { c with path := x * c.path }

@[simp] theorem bd_nil : boundary r [] = 1 := rfl
@[simp] theorem count_nil : counts ([] : Disk I) = 0 := rfl
@[simp] theorem bd_cons (c : Cell I) (w : Disk I) :
    boundary r (c :: w) = c.word r * boundary r w := by simp [boundary]
@[simp] theorem count_cons (c : Cell I) (w : Disk I) :
    counts (c :: w) = c.count + counts w := by simp [counts]
@[simp] theorem bd_append (w v : Disk I) :
    boundary r (w ++ v) = boundary r w * boundary r v := by simp [boundary]
@[simp] theorem count_append (w v : Disk I) :
    counts (w ++ v) = counts w + counts v := by simp [counts]

@[simp] theorem bd_turn (w : Disk I) : boundary r (turn w) = (boundary r w)⁻¹ := by
  induction w with
  | nil => simp [turn]
  | cons c w ih =>
    have he : turn (c :: w) = turn w ++ [{ c with pos := !c.pos }] := by simp [turn]
    rw [he,bd_append,bd_cons,bd_nil,mul_one,ih,bd_cons,mul_inv_rev]
    cases h : c.pos <;> simp [Cell.word,h,mul_assoc]

@[simp] theorem count_turn (w : Disk I) : counts (turn w) = -counts w := by
  induction w with
  | nil => simp [turn]
  | cons c w ih =>
    have he : turn (c :: w) = turn w ++ [{ c with pos := !c.pos }] := by simp [turn]
    rw [he,count_append,count_cons,count_nil,add_zero,ih,count_cons,neg_add_rev]
    cases h : c.pos <;> simp [Cell.count,h]

@[simp] theorem bd_move (x : F₂) (w : Disk I) :
    boundary r (move x w) = x * boundary r w * x⁻¹ := by
  induction w with
  | nil => simp [move]
  | cons c w ih =>
    change boundary r ({c with path := x * c.path} :: move x w) = _
    rw [bd_cons,ih,bd_cons]
    simp [Cell.word,mul_assoc]

@[simp] theorem count_move (x : F₂) (w : Disk I) : counts (move x w) = counts w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change counts ({c with path := x * c.path} :: move x w) = _
    rw [count_cons,ih,count_cons]
    rfl

def fills : Subgroup F₂ where
  carrier := range (boundary r)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by rintro _ _ ⟨w,rfl⟩ ⟨v,rfl⟩; exact ⟨_,bd_append r w v⟩
  inv_mem' := by rintro _ ⟨w,rfl⟩; exact ⟨_,bd_turn r w⟩
instance fills_normal : (fills r).Normal where
  conj_mem := by rintro _ ⟨w,rfl⟩ x; exact ⟨_,bd_move r x w⟩

theorem cell_mem (c : Cell I) : c.word r ∈ N r := by
  have h : r c.idx ∈ N r := subset_normalClosure (mem_range_self _)
  apply (normalN r).conj_mem
  split
  · exact h
  exact (N r).inv_mem h

theorem fill_eq : fills r = N r := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w with
    | nil => exact (N r).one_mem
    | cons c w ih => rw [bd_cons]; exact (N r).mul_mem (cell_mem r _) ih
  apply normalClosure_le_normal
  rintro _ ⟨i,rfl⟩
  exact ⟨[⟨i,true,1⟩],by simp [Cell.word]⟩

def balanced : Subgroup F₂ where
  carrier := {x | ∃ w, boundary r w = x ∧ counts w = 0}
  one_mem' := ⟨[],rfl,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨w,rfl,hw⟩ ⟨v,rfl,hv⟩
    exact ⟨_,bd_append r w v,by rw [count_append,hw,hv,zero_add]⟩
  inv_mem' := by
    rintro _ ⟨w,rfl,hw⟩
    exact ⟨_,bd_turn r w,by rw [count_turn,hw,neg_zero]⟩

theorem comm_balanced : C (π r) ≤ balanced r := by
  apply commutator_le.mpr
  intro a _ b hb
  rw [kernel,← fill_eq] at hb
  obtain ⟨w,rfl⟩ := hb
  exact ⟨move a w ++ turn w,by simp [commutatorElement_def],by simp⟩

end
end IU1077.Presentation
