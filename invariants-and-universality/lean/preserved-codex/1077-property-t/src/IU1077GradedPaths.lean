import IU1077RankBridge
set_option autoImplicit false
open scoped Classical
namespace IU1077.Presentation
noncomputable section
open Function Set Subgroup
variable {I : Type} (r : I → F₂) (grade : I → ℕ)

def below (n : ℕ) : Subgroup F₂ := normalClosure (r '' {i | grade i < n})

/-- The connecting word in the lower-rank normal closure can be
converted to a literal lower-rank disk on the original labels. -/
theorem lower_disk {g : F₂} {n : ℕ} (hg : g ∈ below r grade n) :
    ∃ w : Disk I, boundary r w = g ∧ ∀ j ∈ complexity grade w, j < n := by
  let L := {i // grade i < n}
  let s : L → F₂ := fun i => r i.val
  have he : range s = r '' {i | grade i < n} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,i.property,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩
  rw [below,← he] at hg
  change g ∈ N s at hg
  rw [← fill_eq] at hg
  obtain ⟨w,rfl⟩ := hg
  refine ⟨w.map fun c => ⟨c.idx.val,c.pos,c.path⟩,?_,?_⟩
  · simp only [boundary,List.map_map]
    rfl
  intro j hj
  simp only [complexity,Multiset.mem_coe,List.mem_map] at hj
  obtain ⟨_,⟨c,_,rfl⟩,rfl⟩ := hj
  exact c.idx.property

/-- When a period is powered, the path can end at a different copy
of the period on the second cell. The intervening power commutes with
the defining word. -/
def GradedPair (u : Disk I) : Prop :=
  ∃ (a b : Disk I) (i : I) (s : Bool) (g h z : F₂),
    Slides r u (a ++ ⟨i,s,g⟩ :: ⟨i,!s,h⟩ :: b) ∧
    Commute z (r i) ∧ g⁻¹*h*z⁻¹ ∈ below r grade (grade i)

theorem shift_path {z : F₂} {i : I} (hz : Commute z (r i)) (s : Bool) (g : F₂) :
    (Cell.mk i s (g*z)).word r = (Cell.mk i s g).word r := by
  have h : Commute z (if s then r i else (r i)⁻¹) := by
    split
    · exact hz
    exact hz.inv_right
  unfold Cell.word
  dsimp
  rw [mul_inv_rev,mul_assoc g,h.eq]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem reduce_pair {u : Disk I} (h : GradedPair r grade u) :
    ∃ v, boundary r v = boundary r u ∧ counts v = counts u ∧
      Multiset.IsDershowitzMannaLT (complexity grade v) (complexity grade u) := by
  obtain ⟨a,b,i,s,g,k,z,hs,hz,hl⟩ := h
  obtain ⟨w,hw,hm⟩ := lower_disk r grade hl
  let u' := a ++ ⟨i,s,g⟩ :: ⟨i,!s,g * boundary r w⟩ :: b
  have hd : Dipole r grade u' := ⟨a,b,w,i,s,g,.refl _,hm⟩
  obtain ⟨v,hv,hc,ht⟩ := surgery r grade hd
  obtain ⟨e₁,e₂,e₃⟩ := slide_invariants r grade hs
  refine ⟨v,?_,?_,?_⟩
  · rw [hv,e₁]
    have e : g * boundary r w = k*z⁻¹ := by rw [hw]; group
    simp only [u',bd_append,bd_cons,e,shift_path r hz.inv_left]
  · rw [hc,e₂]
    simp only [u',count_append,count_cons,Cell.count]
  rw [e₃]
  simpa only [u',cx_append,cx_cons] using ht

theorem graded_obstruction (h : ¬ Injective (read r)) :
    ∃ u : Disk I, u ≠ [] ∧ boundary r u = 1 ∧ counts u ≠ 0 ∧ ¬ GradedPair r grade u := by
  let S := {u : Disk I | boundary r u = 1 ∧ counts u ≠ 0}
  obtain ⟨v,_,hv,hc,_⟩ := minimal_sphere r grade h
  obtain ⟨u,hu,hm⟩ := (InvImage.wf (complexity grade)
    Multiset.wellFounded_isDershowitzMannaLT).has_min S ⟨v,hv,hc⟩
  refine ⟨u,fun he => hu.2 (by rw [he,count_nil]),hu.1,hu.2,?_⟩
  intro hd
  obtain ⟨w,hb,hw,hlt⟩ := reduce_pair r grade hd
  exact hm w ⟨hb.trans hu.1,hw.trans_ne hu.2⟩ hlt

end
end IU1077.Presentation
