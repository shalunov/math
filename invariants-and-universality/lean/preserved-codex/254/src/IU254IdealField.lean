import IU254Split
import IU254Fusion
import Mathlib.Basic.Denumerable

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

variable {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The two choices of J in the printed theorem. The witness relation is
analytic on the original product. Its sections need only be positive. -/
theorem printed_254 {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    (I : CellBase J → Set (Set Y)) (hi : SigmaIdealField I)
    (hinv : ∀ x y, sameP x y → I x = I y) (hc : ∀ x, BorelCCC I x)
    (hb : BorelPositivity.{0} I) (R : Set (CellBase J × Y)) (hr : AnalyticSet R)
    (hp : ∀ x, {y | (x,y) ∈ R} ∉ I x) :
    ∃ r : CellBase J → CellBase J, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧ ∃ y, ∀ x, (r x,y) ∈ R := by
  have h0 : 0 ∈ J := hJ.elim (fun h => h.symm ▸ mem_singleton 0)
    (fun h => h.symm ▸ mem_univ 0)
  let _ : Nonempty J := ⟨⟨0,h0⟩⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ (J × ℕ) × ℕ) := nonempty_equiv_of_countable
  obtain ⟨W,hW,hR⟩ := analytic_closed_projection hr
  let _ := upgradeIsCompletelyMetrizable Y
  exact fuse_levels hi hW hR hp e (next_level hJ hi hb hc hinv e)

abbrev OneColumn := ↥({0} : Set ℕ)

theorem printed_254_oneColumn
    (I : CellBase OneColumn → Set (Set Y)) (hi : SigmaIdealField I)
    (hinv : ∀ x y, sameP x y → I x = I y) (hc : ∀ x, BorelCCC I x)
    (hb : BorelPositivity.{0} I) (R : Set (CellBase OneColumn × Y)) (hr : AnalyticSet R)
    (hp : ∀ x, {y | (x,y) ∈ R} ∉ I x) :
    ∃ r : CellBase OneColumn → CellBase OneColumn, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧ ∃ y, ∀ x, (r x,y) ∈ R :=
  printed_254 (J := {0}) (Or.inl rfl) I hi hinv hc hb R hr hp

/-- Relabel the columns, leaving each row and every bit unchanged. -/
def relabel {J L : Type} (e : J ≃ L) : CellBase L ≃ₜ CellBase J where
  toFun x i := x (e i.1,i.2)
  invFun x i := x (e.symm i.1,i.2)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _


theorem printed_254_relabel {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    {L : Type} [Countable L] (e : J ≃ L)
    (I : CellBase L → Set (Set Y)) (hi : SigmaIdealField I)
    (hinv : ∀ x y, sameP x y → I x = I y) (hc : ∀ x, BorelCCC I x)
    (hb : BorelPositivity.{0} I) (R : Set (CellBase L × Y)) (hr : AnalyticSet R)
    (hp : ∀ x, {y | (x,y) ∈ R} ∉ I x) :
    ∃ r : CellBase L → CellBase L, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧ ∃ y, ∀ x, (r x,y) ∈ R := by
  let H := relabel e
  let I' : CellBase J → Set (Set Y) := I ∘ H.symm
  have hi' : SigmaIdealField I' :=
    ⟨fun x => hi.empty (H.symm x),fun x => hi.down (H.symm x),fun x => hi.unions (H.symm x)⟩
  have hinv' (x y : CellBase J) (h : sameP x y) : I' x = I' y :=
    hinv (H.symm x) (H.symm y) (fun j => h (e.symm j))
  have hb' : BorelPositivity.{0} I' := by
    intro D _ _ A hm
    let T (q : CellBase L × D × Y) := (H q.1,q.2)
    let U (q : CellBase J × D) := (H.symm q.1,q.2)
    have ht : Measurable T := (H.continuous.measurable.comp measurable_fst).prodMk measurable_snd
    have hu : Measurable U := (H.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd
    have h := (hb D (T ⁻¹' A) (hm.preimage ht)).preimage hu
    simpa only [preimage, U, T, mem_ofPred_eq, H.apply_symm_apply, I', comp_apply] using h
  let G := H.prodCongr (Homeomorph.refl Y)
  let R' := G '' R
  have hr' : AnalyticSet R' := hr.image_of_continuous G.continuous
  have iffR (x : CellBase J) (y : Y) : (x,y) ∈ R' ↔ (H.symm x,y) ∈ R := by
    change (x,y) ∈ G '' R ↔ G.symm (x,y) ∈ R
    constructor
    · rintro ⟨z,hz,he⟩
      rw [← he,G.symm_apply_apply]
      exact hz
    · exact fun h => ⟨_,h,G.apply_symm_apply _⟩
  have hp' (x : CellBase J) : {y | (x,y) ∈ R'} ∉ I' x := by
    simp only [iffR]
    exact hp (H.symm x)
  obtain ⟨r,cr,ir,ce,y,hy⟩ := printed_254 hJ I' hi' hinv' (fun x => hc (H.symm x)) hb' R' hr' hp'
  refine ⟨H.symm ∘ r ∘ H,H.symm.continuous.comp (cr.comp H.continuous),
    H.symm.injective.comp (ir.comp H.injective),?_,y,fun x => (iffR _ y).1 (hy (H x))⟩
  intro x z i
  change r (H x) (e.symm i.1,i.2) = r (H z) (e.symm i.1,i.2) ↔ _
  rw [ce]
  change x (e (e.symm i.1),i.2) = z (e (e.symm i.1),i.2) ↔ _
  simp

theorem printed_254_nat
    (I : CellBase ℕ → Set (Set Y)) (hi : SigmaIdealField I)
    (hinv : ∀ x y, sameP x y → I x = I y) (hc : ∀ x, BorelCCC I x)
    (hb : BorelPositivity.{0} I) (R : Set (CellBase ℕ × Y)) (hr : AnalyticSet R)
    (hp : ∀ x, {y | (x,y) ∈ R} ∉ I x) :
    ∃ r : CellBase ℕ → CellBase ℕ, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧ ∃ y, ∀ x, (r x,y) ∈ R :=
  printed_254_relabel (J := univ) (Or.inr rfl) (Equiv.Set.univ ℕ) I hi hinv hc hb R hr hp

#print axioms printed_254
#print axioms printed_254_oneColumn
#print axioms printed_254_relabel
#print axioms printed_254_nat

end InvariantsUniversality.LeastSupports.IdealField
