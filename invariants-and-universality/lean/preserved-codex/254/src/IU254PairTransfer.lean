import IU254ChangeOfVariables
import IU254SlotParameterization

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

variable {L : Type*} (s : SlotIndex L)

/-- Translate only the indicated tail of the base cell. The reduced
parameters have no coordinate for the pending slot. -/
noncomputable def tailAction (d : Reduced s) (t : Shift) : Reduced s :=
  (fun i k => Bool.xor (d.1 i k) (slotShift s (fun _ => t) i k),d.2)

theorem tailAction_cancel (d : Reduced s) (t : Shift) :
    tailAction s (tailAction s d t) t = d := by
  refine Prod.ext ?_ rfl
  funext i k
  simp only [tailAction,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem tailAction_difference (d : Reduced s) (t u : Shift) :
    tailAction s (tailAction s d t) (shiftXor t u) = tailAction s d u := by
  refine Prod.ext ?_ rfl
  funext i k
  by_cases h : i = s.1 ∧ s.2.1 ≤ k
  · simp only [tailAction,slotShift,ite_eq_left h,shiftXor,← Bool.xor_assoc]
    simp only [Bool.xor_assoc (d.1 i k) (t _ ) (t _),Bool.xor_self,Bool.xor_false]
  · simp only [tailAction,slotShift,ite_eq_right h,Bool.xor_false]

theorem slotTranslate_pack (d : Reduced s) (t : Shift) :
    slotTranslate s (pack s (d,t)) = pack s (tailAction s d t,t) := by
  refine Prod.ext ?_ ?_
  · rw [pack_base]
    funext i k
    simp only [slotTranslate,tailAction,slotShift,pack_base,pack_bit]
  · change (pack s (d,t)).2 = (pack s (tailAction s d t,t)).2
    funext i
    by_cases h : i = s
    · subst i
      rw [pack_bit,pack_bit]
    · exact (pack_other s d t ⟨i,h⟩).trans (pack_other s (tailAction s d t) t ⟨i,h⟩).symm

theorem continuous_redact : Continuous (redact s) :=
  continuous_fst.comp (pack s).symm.continuous

theorem continuous_tailAction :
    Continuous (fun q : Reduced s × Shift => tailAction s q.1 q.2) := by
  have he : (fun q : Reduced s × Shift => tailAction s q.1 q.2) =
      redact s ∘ slotTranslate s ∘ (pack s) := by
    funext q
    obtain ⟨d,t⟩ := q
    simp only [comp_apply,slotTranslate_pack,redact_pack]
  rw [he]
  exact (continuous_redact s).comp ((continuous_slotTranslate s).comp (pack s).continuous)

theorem tailAction_sameP (d : Reduced s) (t : Shift) :
    sameP d.1 (tailAction s d t).1 := by
  have h := slotTranslate_sameP s (pack s (d,t))
  rwa [slotTranslate_pack,pack_base,pack_base] at h

variable {Y ι κ : Type*} [TopologicalSpace Y] {J : CellBase L → Set (Set Y)}
  {A : Set (Reduced s)} {W : Set ((CellBase L × Y) × Witness)}
  {cols : Reduced s → ι → CellBase L} {S : κ → Finset ι}
  {U : κ → Set Y} {p : κ → ι → Word} {a : Ordinal.{0}}

/-- The generic single-shift test before taking sections. -/
theorem generic_single_shift (hInv : ∀ x y, sameP x y → J x = J y)
    (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A)
    (hgen : ∀ᶠ d in residual (Reduced s), d ∈ A → d ∈ patchTest J Prod.fst W cols S U p a) :
    ∀ᶠ q in residual (Reduced s × Shift), q.1 ∈ A →
      ∀ j, patch W cols S U p a j (tailAction s q.1 q.2) ∉ J q.1.1 := by
  have ho := translate_open (tailAction s) (continuous_tailAction s) (tailAction_cancel s)
  have ht := tendsto_residual_of_isOpenMap (continuous_tailAction s) ho
  refine (ht.eventually hgen).mono ?_
  intro q hq hd j
  rw [hInv _ _ (tailAction_sameP s q.1 q.2)]
  exact hq (hst _ hd _) j

def pairSuccess (s : SlotIndex L) (J : CellBase L → Set (Set Y)) (A : Set (Reduced s))
    (W : Set ((CellBase L × Y) × Witness)) (cols : Reduced s → ι → CellBase L)
    (S : κ → Finset ι) (U : κ → Set Y) (p : κ → ι → Word) (a : Ordinal.{0}) :
    Set (Reduced s × Shift × Shift) :=
  {q | q.1 ∈ A ∧ ∀ j, patch W cols S U p a j (tailAction s q.1 q.2.1) ∩
    patch W cols S U p a j (tailAction s q.1 q.2.2) ∉ J q.1.1}

/-- Pass from a nonmeager family of simultaneous pairs to the single
fresh slot. The actual parameter map is (d,t,u) ↦ pack(d+t,u-t).
Both evaluations of the reduced columns use no data from the slot. -/
theorem nonmeagre_slot_of_pairs (hInv : ∀ x y, sameP x y → J x = J y)
    (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A)
    (hpairs : ¬ IsMeagre (pairSuccess s J A W cols S U p a)) :
    ¬ IsMeagre (redact s ⁻¹' A ∩ {d | ∀ j,
      patch W (cols ∘ redact s) S U p a j d ∩
      patch W (cols ∘ redact s) S U p a j (slotTranslate s d) ∉ J d.1}) := by
  obtain ⟨hc,ho⟩ := pair_projection_open (tailAction s) (continuous_tailAction s)
    (tailAction_cancel s)
  intro h
  have hm := h.preimage_of_isOpenMap ((pack s).continuous.comp hc) ((pack s).isOpenMap.comp ho)
  apply hpairs
  apply hm.mono
  rintro ⟨d,t,u⟩ ⟨hd,hj⟩
  let x := pack s (tailAction s d t,shiftXor t u)
  refine ⟨?_,?_⟩
  · change redact s x ∈ A
    rw [show redact s x = tailAction s d t from redact_pack _ _ _]
    exact hst _ hd _
  · intro j
    change patch W cols S U p a j (redact s x) ∩
      patch W cols S U p a j (redact s (slotTranslate s x)) ∉ J x.1
    simp only [x,slotTranslate_pack,redact_pack,tailAction_difference,pack_base,
      ← hInv _ _ (tailAction_sameP s d t)]
    exact hj j

#print axioms generic_single_shift
#print axioms nonmeagre_slot_of_pairs

end InvariantsUniversality.LeastSupports.IdealField
