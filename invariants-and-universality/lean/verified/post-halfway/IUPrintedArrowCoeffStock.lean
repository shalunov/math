import IUPrintedDegreeCNFConcatStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 4100000

theorem arrow_sums_lt_power (E : List Ordinal.{u}) (e : Ordinal.{u})
    (h : ∀ d∈E,d<e) : sums E<(ω : Ordinal.{u})^e := by
  induction E with
  | nil => exact opow_pos _ omega0_pos
  | cons d E ih =>
    rw [sums_cons]
    exact isPrincipal_add_omega0_opow e
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (h d List.mem_cons_self))
      (ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)))

theorem arrow_sums_lt_of_lex {L M : List Ordinal.{u}} (h : List.Lex (·<·) L M)
    (hL : L.Pairwise (·≥·)) (hM : M.Pairwise (·≥·)) : sums L<sums M := by
  induction h with
  | nil =>
    rw [sums_cons]
    exact (opow_pos _ omega0_pos).trans_le le_self_add
  | @rel d L e M h =>
    have hle : ∀ q∈d::L,q<e := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h
      · exact ((List.pairwise_cons.mp hL).1 q hq).trans_lt h
    exact (arrow_sums_lt_power _ e hle).trans_le (sums_ge_mem List.mem_cons_self)
  | cons h ih =>
    simp only [sums_cons]
    exact add_lt_add_right (ih (List.pairwise_cons.mp hL).2 (List.pairwise_cons.mp hM).2) _

theorem arrow_sums_lt_iff_lex {L M : List Ordinal.{u}}
    (hL : L.Pairwise (·≥·)) (hM : M.Pairwise (·≥·)) :
    sums L<sums M ↔ List.Lex (·<·) L M := by
  constructor
  · intro h
    rcases lt_trichotomy L M with ht|rfl|ht
    · exact List.lex_lt.mpr ht
    · exact (lt_irrefl _ h).elim
    · exact (lt_asymm h (arrow_sums_lt_of_lex (List.lex_lt.mpr ht) hM hL)).elim
  · exact fun h=>arrow_sums_lt_of_lex h hL hM

theorem arrow_sums_injective_sorted {L M : List Ordinal.{u}}
    (hL : L.Pairwise (·≥·)) (hM : M.Pairwise (·≥·)) (h : sums L=sums M) : L=M := by
  rcases lt_trichotomy L M with ht|he|ht
  · exact (ne_of_lt (arrow_sums_lt_of_lex (List.lex_lt.mpr ht) hL hM) h).elim
  · exact he
  · exact (ne_of_lt (arrow_sums_lt_of_lex (List.lex_lt.mpr ht) hM hL) h.symm).elim

def ArrowCoeffLT (L M : List Ordinal.{u}) : Prop :=
  ∃ e : Ordinal.{u},L.count e<M.count e ∧ ∀ d : Ordinal.{u},e<d→L.count d=M.count d

theorem arrowCoeffLT_asymm {L M : List Ordinal.{u}} (h : ArrowCoeffLT L M) : ¬ArrowCoeffLT M L := by
  rintro ⟨e,he,hET⟩
  obtain ⟨f,hf,hFT⟩ := h
  rcases lt_trichotomy e f with hef|rfl|hfe
  · exact hf.ne (hET f hef).symm
  · exact lt_asymm he hf
  · exact he.ne (hFT e hfe).symm

theorem count_zero_of_all_lt (L : List Ordinal.{u}) (e : Ordinal.{u}) (h : ∀ d∈L,d<e) :
    L.count e=0 := List.count_eq_zero_of_not_mem (fun he=>lt_irrefl _ (h e he))

theorem count_zero_above_cons {e d : Ordinal.{u}} {L : List Ordinal.{u}}
    (hL : (e::L).Pairwise (·≥·)) (h : e<d) : (e::L).count d=0 :=
  count_zero_of_all_lt _ d (fun q hq=>by
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h
    · exact ((List.pairwise_cons.mp hL).1 q hq).trans_lt h)

theorem arrowCoeffLT_of_lex {L M : List Ordinal.{u}} (h : List.Lex (·<·) L M)
    (hL : L.Pairwise (·≥·)) (hM : M.Pairwise (·≥·)) : ArrowCoeffLT L M := by
  induction h with
  | @nil e M =>
    refine ⟨e,?_,fun d hd=>?_⟩
    · simp
    · rw [count_zero_above_cons hM hd]
      rfl
  | @rel d L e M he =>
    refine ⟨e,?_,fun q hq=>?_⟩
    · rw [count_zero_above_cons hL he]
      simp
    · rw [count_zero_above_cons hL (he.trans hq),count_zero_above_cons hM hq]
  | @cons d L M h ih =>
    obtain ⟨e,hE,hEt⟩ := ih (List.pairwise_cons.mp hL).2 (List.pairwise_cons.mp hM).2
    refine ⟨e,?_,fun q hq=>?_⟩
    · by_cases he : d=e <;> simp [he,hE]
    · by_cases he : d=q <;> simp [he,hEt q hq]

theorem arrowCoeffLT_iff_sums_lt {L M : List Ordinal.{u}}
    (hL : L.Pairwise (·≥·)) (hM : M.Pairwise (·≥·)) :
    ArrowCoeffLT L M ↔ sums L<sums M := by
  constructor
  · intro h
    rcases lt_trichotomy L M with hl|rfl|hl
    · exact arrow_sums_lt_of_lex (List.lex_lt.mpr hl) hL hM
    · exact (arrowCoeffLT_asymm h h).elim
    · exact (arrowCoeffLT_asymm h (arrowCoeffLT_of_lex (List.lex_lt.mpr hl) hM hL)).elim
  · exact fun h=>arrowCoeffLT_of_lex ((arrow_sums_lt_iff_lex hL hM).mp h) hL hM

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrowCoeffLT_iff_sums_lt
