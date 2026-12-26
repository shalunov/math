import MBV.BpFrame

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
namespace Bip
variable {r : Cardinal.{u}}
local notation "W" => DeltaCount.Stage r
local notation "U" => DeltaCount.Stage ρ × DeltaCount.Stage ρ

/-- Consecutive slots and the two ambient degree tests. -/
def pathSlot (H : BooleanSimpleGraph B V) (v : V) (s : W × W) (p : U) : B :=
  (ports (H.bit v) W).atSlot s.1 p.1 ⊓ (ports (H.bit p.1) W).atSlot s.2 p.2 ⊓
  (degreeAt (H.bit p.1) r ⊓ degreeAt (H.bit p.2) r)

theorem path_unique (H : BooleanSimpleGraph B V) (v : V) (s : W × W)
    (p q : U) (ne : p ≠ q) : Disjoint (pathSlot H v s p) (pathSlot H v s q) := by
  rcases eq_or_ne p.1 q.1 with e|h
  · have n : p.2 ≠ q.2 := fun h => ne (Prod.ext e h)
    have d := (ports (H.bit p.1) W).single s.2 p.2 q.2 n
    apply Disjoint.mono (inf_le_left.trans inf_le_right) _ d
    rw [e]
    exact inf_le_left.trans inf_le_right
  exact ((ports (H.bit v) W).single s.1 p.1 q.1 h).mono
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left)

def around (H : BooleanSimpleGraph B V) (v : V) (s : W × W) (x : V) : B :=
  ⨆ p : U, pathSlot H v s p ⊓ (H.bit p.1 x ⊔ H.bit p.2 x)

theorem around_short (hr : ℵ₀ ≤ r) (H : BooleanSimpleGraph B V) (v : V) (s : W × W) :
    ShortMenu r (around H v s) := by
  have size : #(W ⊕ W) = #W := by
    simp only [mk_sum,Cardinal.lift_id,show #W = r from mk_ord_toType _,Cardinal.add_eq_self hr]
  obtain ⟨e⟩ := Cardinal.eq.mp size.symm
  let A (p : U) : W ⊕ W → V → B :=
    Sum.elim (ports (H.bit p.1) W).atSlot (ports (H.bit p.2) W).atSlot
  have single (p : U) (i : W ⊕ W) (x y : V) (ne : x ≠ y) : Disjoint (A p i x) (A p i y) := by
    cases i with
    | inl i => exact (ports (H.bit p.1) W).single i x y ne
    | inr i => exact (ports (H.bit p.2) W).single i x y ne
  let F (i : W ⊕ W) (x : V) := ⨆ p : U, pathSlot H v s p ⊓ A p i x
  refine ⟨fun j => F (e j),?_,?_⟩
  · intro j x y ne
    apply disjoint_iff_inf_le.mpr
    unfold F
    rw [iSup_inf_eq]
    refine iSup_le fun p => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun q => ?_
    rcases eq_or_ne p q with rfl|n
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.mp (single p _ x y ne))
    exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.mp (path_unique H v s p q n))
  intro x
  rw [e.surjective.iSup_comp (fun i => F i x)]
  unfold F around
  rw [iSup_comm]
  apply iSup_congr
  intro p
  rw [← inf_iSup_eq]
  have ha : pathSlot H v s p ≤ upperDegree (H.bit p.1) W :=
    inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hc : pathSlot H v s p ≤ upperDegree (H.bit p.2) W :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have union : (⨆ i, A p i x) =
      (⨆ i, (ports (H.bit p.1) W).atSlot i x) ⊔
      (⨆ i, (ports (H.bit p.2) W).atSlot i x) := by
    refine le_antisymm (iSup_le fun i => ?_) (sup_le ?_ ?_)
    · cases i with
      | inl i => exact le_sup_of_le_left (le_iSup (fun j => (ports (H.bit p.1) W).atSlot j x) i)
      | inr i => exact le_sup_of_le_right (le_iSup (fun j => (ports (H.bit p.2) W).atSlot j x) i)
    · exact iSup_le fun i => le_iSup_of_le (Sum.inl i) le_rfl
    exact iSup_le fun i => le_iSup_of_le (Sum.inr i) le_rfl
  rw [union,(ports (H.bit p.1) W).exactList,(ports (H.bit p.2) W).exactList,
    inf_sup_left,← inf_assoc,inf_eq_left.mpr ha,← inf_assoc,inf_eq_left.mpr hc,inf_sup_left]

theorem square_chart (hr : ℵ₀ ≤ r) (H : BooleanSimpleGraph B V) (v : V) (s : W × W) :
    ∃ t : PartialLabels P U W, ∀ z, (⨆ i, t.a i z) =
      around H v s z.1 ⊓ around H v s z.2 := by
  apply chart_of_short
  have size : #(W × W) = #W := by
    simp only [mk_prod,Cardinal.lift_id,show #W = r from mk_ord_toType _,Cardinal.mul_eq_self hr]
  obtain ⟨e⟩ := Cardinal.eq.mp size.symm
  obtain ⟨f,hf,eq⟩ := around_short hr H v s
  let F (i : W × W) (z : U) := f i.1 z.1 ⊓ f i.2 z.2
  refine ⟨fun j => F (e j),?_,?_⟩
  · intro j z w ne
    rcases eq_or_ne z.1 w.1 with h|n
    · exact (hf _ _ _ (show z.2 ≠ w.2 from fun e => ne (Prod.ext h e))).mono inf_le_right inf_le_right
    exact (hf _ _ _ n).mono inf_le_left inf_le_left
  intro z
  change _ = around H v s z.1 ⊓ around H v s z.2
  rw [e.surjective.iSup_comp (fun i => F i z),← eq,← eq,iSup_inf_eq]
  refine le_antisymm (iSup_le fun i => le_iSup_of_le i.1 ?_) ?_
  · exact inf_le_inf le_rfl (le_iSup (fun j => f j z.2) i.2)
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun j => le_iSup_of_le (i,j) le_rfl

#print axioms path_unique
#print axioms around_short
#print axioms square_chart
end Bip
end MixedBV
end
