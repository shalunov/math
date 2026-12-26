import IU1077RelatorBasis
import Mathlib.Data.Multiset.DershowitzManna

set_option autoImplicit false
open scoped Classical
namespace IU1077.Presentation
noncomputable section
open Function Subgroup

variable {I : Type} (r : I → F₂) (grade : I → ℕ)

def complexity (w : Disk I) : Multiset ℕ := ↑(w.map fun c => grade c.idx)
@[simp] theorem cx_append (u v : Disk I) :
    complexity grade (u ++ v) = complexity grade u + complexity grade v := by
  simp only [complexity,List.map_append,Multiset.coe_add]
@[simp] theorem cx_cons (c : Cell I) (u : Disk I) :
    complexity grade (c :: u) = {grade c.idx} + complexity grade u := by
  rw [Multiset.singleton_add]
  rfl
@[simp] theorem cx_move (g : F₂) (u : Disk I) :
    complexity grade (move g u) = complexity grade u := by
  simp only [complexity,move,List.map_map]
  rfl
@[simp] theorem cx_turn (u : Disk I) :
    complexity grade (turn u) = complexity grade u := by
  simp only [complexity,turn,List.map_map,List.map_reverse,Multiset.coe_reverse]
  rfl

/-- Peiffer interchanges of a pair of consecutive conjugates. -/
inductive Slides : Disk I → Disk I → Prop where
  | refl (u) : Slides u u
  | swap (a b : Cell I) (u v : Disk I) :
    Slides (u ++ a :: b :: v) (u ++ {b with path := a.word r * b.path} :: a :: v)
  | symm {u v} : Slides u v → Slides v u
  | trans {u v w} : Slides u v → Slides v w → Slides u w

theorem slide_invariants {u v : Disk I} (h : Slides r u v) :
    boundary r u = boundary r v ∧ counts u = counts v ∧ complexity grade u = complexity grade v := by
  induction h with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.1.symm,ih.2.2.symm⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩
  | swap a b u v =>
    have he : ({b with path := a.word r * b.path} : Cell I).word r =
        a.word r * b.word r * (a.word r)⁻¹ := by simp only [Cell.word,mul_assoc,mul_inv_rev]
    refine ⟨?_,?_,?_⟩
    · simp only [bd_append,bd_cons,he,mul_assoc,inv_mul_cancel_left]
    · simp only [count_append,count_cons,Cell.count]
      ac_rfl
    simp only [cx_append,cx_cons]
    ac_rfl

/-- A pair whose connecting word bounds a disk of strictly smaller rank.
The lower disk can have arbitrarily many faces. -/
def Dipole (u : Disk I) : Prop :=
  ∃ (a b w : Disk I) (i : I) (s : Bool) (g : F₂),
    Slides r u (a ++ ⟨i,s,g⟩ :: ⟨i,!s,g * boundary r w⟩ :: b) ∧
    ∀ j ∈ complexity grade w, j < grade i

theorem surgery {u : Disk I} (h : Dipole r grade u) :
    ∃ v, boundary r v = boundary r u ∧ counts v = counts u ∧
      Multiset.IsDershowitzMannaLT (complexity grade v) (complexity grade u) := by
  obtain ⟨a,b,w,i,s,g,hs,hl⟩ := h
  obtain ⟨e₁,e₂,e₃⟩ := slide_invariants r grade hs
  let z := if s then r i else (r i)⁻¹
  let v := move g (move z w ++ turn w)
  have hv : boundary r v =
      (Cell.mk i s g).word r * (Cell.mk i (!s) (g * boundary r w)).word r := by
    unfold v z
    cases s <;> simp [Cell.word,mul_assoc]
  refine ⟨a ++ v ++ b,?_,?_,?_⟩
  · rw [e₁,bd_append,bd_append,hv,bd_append,bd_cons,bd_cons]
    simp only [mul_assoc]
  · rw [e₂]
    cases s <;> simp [v,Cell.count]
  rw [e₃]
  simp only [v,cx_append,cx_cons,cx_move,cx_turn]
  refine ⟨complexity grade a + complexity grade b,complexity grade w + complexity grade w,
    {grade i} + {grade i},by simp,by ac_rfl,by ac_rfl,?_⟩
  intro j hj
  exact ⟨grade i,by simp,hl j ((Multiset.mem_add.mp hj).elim id id)⟩

/-- A nonzero relation among the proposed basis elements produces an actual
nonempty spherical factorization with no graded dipole after interchanges. -/
theorem minimal_sphere (h : ¬ Injective (read r)) :
    ∃ u : Disk I, u ≠ [] ∧ boundary r u = 1 ∧ counts u ≠ 0 ∧ ¬ Dipole r grade u := by
  let S := {u : Disk I | boundary r u = 1 ∧ counts u ≠ 0}
  have hs : S.Nonempty := by
    have he : (read r).ker ≠ ⊥ := mt (read r).ker_eq_bot_iff.mp h
    obtain ⟨⟨z,hz⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp he
    obtain ⟨u,hu,hw⟩ := (sphere_iff r z.toAdd).mp hz
    exact ⟨u,hu,fun hh => hne (Subtype.ext (Multiplicative.toAdd.injective (hw.symm.trans hh)))⟩
  obtain ⟨u,hu,hm⟩ := (InvImage.wf (complexity grade)
    Multiset.wellFounded_isDershowitzMannaLT).has_min S hs
  refine ⟨u,fun he => hu.2 (by rw [he,count_nil]),hu.1,hu.2,?_⟩
  intro hd
  obtain ⟨v,hb,hc,hlt⟩ := surgery r grade hd
  exact hm v ⟨hb.trans hu.1,hc.trans_ne hu.2⟩ hlt

end
end IU1077.Presentation
