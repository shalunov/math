import MBV.BpFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 150000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P I : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "S" => DeltaCount.Stage

namespace TwinBlocks

/-- On one side at a fixed level the anchor is followed by the
original vertices and an equally large set of new vertices. -/
abbrev Cell (a : Cardinal.{u}) := Option (S a ⊕ S a)
abbrev Half (b : I → Cardinal.{u}) := Σ i, Cell (b i)
abbrev Point (b : I → Cardinal.{u}) := Bool × Half b

theorem cell_size {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) : #(Cell a) = a := by
  unfold Cell
  rw [mk_option,mk_sum,Cardinal.lift_id,mk_ord_toType,add_eq_self ha,
    add_eq_left ha (one_le_aleph0.trans ha)]

variable {b : I → Cardinal.{u}}

theorem many (hi : ∀ i, ℵ₀ ≤ b i) (lt : ∀ i, b i < ρ)
    (cof : ∀ a < ρ, ∃ i, a < b i) (small : ∀ i, #I ≤ b i) (hr : ℵ₀ ≤ ρ) :
    #(Half b) = ρ := by
  apply le_antisymm
  · obtain ⟨i,_⟩ := cof 0 (aleph0_pos.trans_le hr)
    unfold Half
    rw [mk_sigma]
    apply (Cardinal.sum_le_mk_mul_iSup _).trans
    exact (mul_le_mul' ((small i).trans (lt i).le)
      (ciSup_le' fun j => (cell_size (hi j)).trans_le (lt j).le)).trans_eq
      ((mul_eq_max hr hr).trans (max_self _))
  · apply le_of_not_gt
    intro h
    obtain ⟨i,le⟩ := cof _ h
    let f (z : Cell (b i)) : Half b := ⟨i,z⟩
    have inj : Function.Injective f := fun _ _ e => eq_of_heq (Sigma.mk.inj e).2
    exact le.not_ge ((cell_size (hi i)).symm.trans_le (mk_le_of_injective inj))

theorem point_size (h : #(Half b) = ρ) (hr : ℵ₀ ≤ ρ) : #(Point b) = ρ := by
  apply le_antisymm
  · unfold Point
    rw [mk_prod,mk_bool,Cardinal.lift_two,Cardinal.lift_uzero,h]
    exact (mul_le_mul' ((show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans hr) (le_refl ρ)).trans_eq
      ((mul_eq_max hr hr).trans (max_self _))
  · exact h.symm.trans_le (mk_le_of_injective (show Function.Injective
      (fun x : Half b => (false,x)) from fun _ _ e => congrArg Prod.snd e))

variable (G : ∀ i, BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage (b i)))

/-- Cross-incidence. Opposite anchors see one another unconditionally.
An anchor sees every opposite block through its own cut. -/
def cross : Half b → Half b → B
  | ⟨_,none⟩, ⟨_,none⟩ => ⊤
  | ⟨i,none⟩, ⟨j,some _⟩ => if b j ≤ b i then ⊤ else ⊥
  | ⟨i,some _⟩, ⟨j,none⟩ => if b i ≤ b j then ⊤ else ⊥
  | ⟨i,some (.inl x)⟩, ⟨j,some (.inl y)⟩ =>
      if h : j = i then (G i).bit x (h ▸ y) else ⊥
  | ⟨i,some _⟩, ⟨j,some _⟩ => if j = i then ⊤ else ⊥

theorem cross_symm (x y : Half b) : cross G x y = cross G y x := by
  obtain ⟨i,_|x|x⟩ := x <;> obtain ⟨j,_|y|y⟩ := y <;> simp only [cross]
  · by_cases h : j = i
    · subst j
      simpa using (G i).symm x y
    · simp [h,Ne.symm h]
  all_goals rw [@eq_comm _ j i]

def graph : BooleanSimpleGraph B (Point b) where
  bit x y := if x.1 = y.1 then ⊥ else cross G x.2 y.2
  symm x y := by rw [cross_symm G]; simp only [eq_comm]
  loopless x := ite_eq_left rfl

theorem high_anchor (x : Point b) (i : I) (h : b x.2.1 ≤ b i) :
    (graph G).bit x (!x.1,⟨i,none⟩) = ⊤ := by
  obtain ⟨s,j,_|y⟩ := x <;> cases s <;> simp only [graph,cross] <;>
    first | rfl | exact ite_eq_left h

theorem padding (x : Point b) (y : S (b x.2.1)) :
    (graph G).bit x (!x.1,⟨x.2.1,some (.inr y)⟩) = ⊤ := by
  obtain ⟨s,i,_|z|z⟩ := x <;> cases s <;> simp [graph,cross]

theorem far (x : Point b) (i : I) (h : b x.2.1 < b i) (y : S (b i)) :
    (graph G).bit x (!x.1,⟨i,some (.inr y)⟩) = ⊥ := by
  have hn : i ≠ x.2.1 := fun e => h.ne (congrArg b e.symm)
  obtain ⟨s,j,_|z|z⟩ := x <;> cases s <;> simp only [graph,cross] <;>
    first | exact ite_eq_right h.not_ge | exact ite_eq_right hn

/-- Every possible neighbor is an opposite anchor or lies in an
opposite block whose size is at most that of the current level. -/
theorem support (hi : ∀ i, ℵ₀ ≤ b i) (small : ∀ i, #I ≤ b i) (x : Point b) :
    #{y | (graph G).bit x y ≠ ⊥} ≤ b x.2.1 := by
  let i := x.2.1
  let J := {j // b j ≤ b i}
  let U := Σ j : J, Cell (b j.val)
  have size : #U ≤ b i := by
    have hj : #J ≤ b i :=
      (mk_le_of_injective (Subtype.val_injective (p := fun j => b j ≤ b i))).trans (small i)
    unfold U
    rw [mk_sigma]
    apply (Cardinal.sum_le_mk_mul_iSup _).trans
    have bound (j : J) : #(Cell (b j.val)) ≤ b i :=
      (cell_size (hi j.val)).trans_le j.property
    exact (mul_le_mul' hj (ciSup_le' bound)).trans_eq
      ((mul_eq_max (hi i) (hi i)).trans (max_self _))
  let f (j : I) : Point b := (!x.1,⟨j,none⟩)
  let g (t : U) : Point b := (!x.1,⟨t.1.val,t.2⟩)
  have sub : {y | (graph G).bit x y ≠ ⊥} ⊆ range f ∪ range g := by
    rintro ⟨s,j,t⟩ ne
    have e : s = !x.1 := by
      have hn : x.1 ≠ s := fun h => ne (ite_eq_left h)
      cases s <;> cases hx : x.1 <;> first | rfl | exact (hn hx).elim
    subst s
    cases t with
    | none => exact Or.inl ⟨j,rfl⟩
    | some t =>
      by_cases h : b j ≤ b i
      · exact Or.inr ⟨⟨⟨j,h⟩,some t⟩,rfl⟩
      have hn : j ≠ i := fun e => h (congrArg b e).le
      apply (ne _).elim
      change (if x.1 = !x.1 then (⊥ : B) else cross G x.2 ⟨j,some t⟩) = ⊥
      split
      · rfl
      change ¬b j ≤ b x.2.1 at h
      change j ≠ x.2.1 at hn
      obtain ⟨_,w,_|y|y⟩ := x <;> cases t <;>
        simp only [cross,ite_eq_right h,ite_eq_right hn,dite_eq_right hn]
  exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
    (Cardinal.add_le_of_le (hi i) (mk_range_le.trans (small i)) (mk_range_le.trans size)))

#print axioms Cell
#print axioms Half
#print axioms Point
#print axioms cell_size
#print axioms many
#print axioms point_size
#print axioms cross
#print axioms cross_symm
#print axioms graph
#print axioms high_anchor
#print axioms padding
#print axioms far
#print axioms support
end TwinBlocks
end MixedBV
end
