import MBV.FilCopies

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

variable {W : Type u} {θ : Cardinal.{u}} {H : FirstHost P ρ k W}
open scoped Classical
namespace ListBook
local notation "S" => DeltaCount.Stage
local notation "U" => Copies ρ k W
variable (K : ∀ i : CardTail ρ k true, ListBook H θ i)

/-- Two different neighbors over one name can coexist at a low vertex
only at its own entry. An earlier neighbor reaches the present entry,
so its degree forces the unique-copy rule. -/
private theorem separate_or_present (v y z : U) (low : H.val v.2.1 < entry v.1)
    (ne : y ≠ z) (eq : y.2.1 = z.2.1) :
    Disjoint ((raw K).bit v y) ((raw K).bit v z) ∨
    (H.node v.2.1 = v.1 ∧ ∃ (w : W) (i j : S (entry v.1)), i ≠ j ∧
      y = ⟨v.1,w,i⟩ ∧ z = ⟨v.1,w,j⟩) := by
  by_cases hy : (raw K).bit v y = ⊥
  · exact Or.inl (hy.symm ▸ disjoint_bot_left)
  by_cases hz : (raw K).bit v z = ⊥
  · exact Or.inl (hz.symm ▸ disjoint_bot_right)
  obtain ⟨hv,hy'⟩ := live_of_raw K hy
  have hz' := (live_of_raw K hz).2
  have hj := hy'.symm.trans ((congrArg H.node eq).trans hz')
  rcases y with ⟨i,x,l⟩
  rcases z with ⟨j,w,m⟩
  change i = j at hj
  subst j
  change x = w at eq
  subst w
  have hn : l ≠ m := fun h => ne (by rw [h])
  have le : entry i ≤ entry v.1 := le_of_not_gt fun h =>
    low.not_ge (h.le.trans (reaches K hy h))
  rcases le.eq_or_lt with h | h
  · have e := node_inj h
    subst i
    exact Or.inr ⟨hv,x,l,m,hn,rfl,rfl⟩
  have rev : (raw K).bit (⟨i,x,l⟩ : U) v ≠ ⊥ := by rw [(raw K).symm]; exact hy
  have high : entry i ≤ H.val x := h.le.trans (reaches K rev h)
  change H.node x = i at hy'
  have valid (a : S (entry i)) :
      (raw K).bit v (⟨i,x,a⟩ : U) ≤ (K i).valid x a := by
    have hl : (raw K).bit v (⟨i,x,a⟩ : U) ≤ liveCopy K (⟨i,x,a⟩ : U) :=
      inf_le_left.trans (inf_le_left.trans inf_le_right)
    exact hl.trans_eq (ite_eq_left hy')
  exact Or.inl (((K i).single x hy' high l m hn).mono (valid l) (valid m))

/-- The stamp already distinguishes all simultaneous neighbors at a
low vertex, including distinct copies at its own entry. -/
theorem mark_disjoint (v y z : U) (low : H.val v.2.1 < entry v.1)
    (ne : y ≠ z) (eq : stamp v.1 y = stamp v.1 z) :
    Disjoint ((raw K).bit v y) ((raw K).bit v z) := by
  rcases separate_or_present K v y z low ne (congrArg Prod.fst eq) with
    h | ⟨_,x,l,m,hn,rfl,rfl⟩
  · exact h
  rw [stamp_same,stamp_same] at eq
  exact (hn (Option.some.inj (congrArg Prod.snd eq))).elim

/-- Below the bottom threshold the list itself excludes simultaneous
different copies of one name at the same entry. -/
theorem bottom_disjoint (hk : θ < k) (v y z : U) (tiny : H.val v.2.1 < θ)
    (ne : y ≠ z) (eq : y.2.1 = z.2.1) :
    Disjoint ((raw K).bit v y) ((raw K).bit v z) := by
  have low : H.val v.2.1 < entry v.1 := (tiny.trans hk).trans_le v.1.property.1
  rcases separate_or_present K v y z low ne eq with h | ⟨hv,x,l,m,hn,rfl,rfl⟩
  · exact h
  have rule (j : S (entry v.1)) : (raw K).bit v (⟨v.1,x,j⟩ : U) ≤
      (K v.1).allow v.2.1 v.2.2 (x,some j) := by
    rw [← stamp_same]
    exact local_rule K low _
  exact ((K v.1).bottom v.2.1 hv tiny v.2.2 x l m hn).mono (rule l) (rule m)

#check mark_disjoint
#check bottom_disjoint
#print axioms separate_or_present
#print axioms mark_disjoint
#print axioms bottom_disjoint
end ListBook
end MixedBV
end
