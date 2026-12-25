import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.Linarith

/-! The deterministic matroid construction of Section 12. Here b = d-r. -/
noncomputable section
open Finset
namespace Cube.Labels
variable {V I : Type} [DecidableEq V] [DecidableEq I] {A : I → Finset V}
variable {d r L b : ℕ} {J K H : Finset I} {X Y : Finset V}

def unionOf (A : I → Finset V) (K : Finset I) := K.biUnion A

structure Expansion (A : I → Finset V) (d r b L : ℕ) : Prop where
  size : ∀ i, (A i).card = d
  pos : 0 < r
  diff : d = r + b
  length : 4*d ≤ r*L
  expand : ∀ K : Finset I, K.card ≤ L + 1 →
    2 * (b*K.card) + r*K.card ≤ 2 * (unionOf A K).card

def admiss (J : Finset I) (L : ℕ) (K : Finset I) := K ⊆ J ∧ K.card ≤ L
def ind (A : I → Finset V) (d b L : ℕ) (J : Finset I) (X : Finset V) :=
  X.card ≤ d ∧ ∀ K, admiss J L K → b*K.card ≤ (unionOf A K \ X).card

def tight (A : I → Finset V) (b L : ℕ) (J : Finset I) (X : Finset V) (K : Finset I) :=
  admiss J L K ∧ b*K.card = (unionOf A K \ X).card

lemma submod (A : I → Finset V) (K H : Finset I) (X : Finset V) :
    (unionOf A (K ∪ H) \ X).card + (unionOf A (K ∩ H) \ X).card ≤
    (unionOf A K \ X).card + (unionOf A H \ X).card := by
  have eq : unionOf A (K ∪ H) \ X = (unionOf A K \ X) ∪ (unionOf A H \ X) := by
    ext x
    simp only [unionOf,mem_sdiff,mem_biUnion,mem_union]
    grind
  have ss : unionOf A (K ∩ H) \ X ⊆ (unionOf A K \ X) ∩ (unionOf A H \ X) := by
    intro x hx
    simp only [unionOf,mem_sdiff,mem_biUnion,mem_inter] at *
    grind
  rw [eq,← card_union_add_card_inter (unionOf A K \ X) (unionOf A H \ X)]
  exact Nat.add_le_add_left (card_le_card ss) _

omit [DecidableEq I] in
lemma small (e : Expansion A d r b L) (h : tight A b L J X K) :
    r*K.card ≤ 2*X.card := by
  have h1 := e.expand K (h.1.2.trans (Nat.le_succ _))
  have h2 := card_le_card_sdiff_add_card (s := unionOf A K) (t := X)
  have h3 := h.2
  omega

lemma combine (e : Expansion A d r b L) (x : ind A d b L J X)
    (hk : tight A b L J X K) (hh : tight A b L J X H) :
    tight A b L J X (K ∪ H) := by
  have u : admiss J L (K ∪ H) := by
    refine ⟨union_subset hk.1.1 hh.1.1, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ e.pos
    apply (Nat.mul_le_mul_left r (card_union_le K H)).trans
    rw [Nat.mul_add]
    have l := e.length
    have h := x.1
    have h1 := small e hk
    have h2 := small e hh
    omega
  have i : admiss J L (K ∩ H) :=
    ⟨inter_subset_left.trans hk.1.1,(card_le_card inter_subset_left).trans hk.1.2⟩
  have eq := congrArg (fun n => b*n) (card_union_add_card_inter K H)
  simp only [Nat.mul_add] at eq
  have t := submod A K H X
  have z := x.2 _ i
  have k := hk.2
  have v := hh.2
  exact ⟨u, le_antisymm (x.2 _ u) (by omega)⟩

lemma largest (e : Expansion A d r b L) (x : ind A d b L J X) :
    ∃ K, tight A b L J X K ∧ ∀ H, tight A b L J X H → H ⊆ K := by
  classical
  let S := J.powerset.filter (tight A b L J X)
  have h0 : ∅ ∈ S := by simp [S,tight,admiss,unionOf]
  obtain ⟨K,hK,hm⟩ := S.exists_max_image Finset.card ⟨∅,h0⟩
  have hk := (mem_filter.mp hK).2
  refine ⟨K,hk,fun H hH => ?_⟩
  have t := combine e x hk hH
  have h := hm _ (mem_filter.mpr ⟨mem_powerset.mpr t.1.1,t⟩)
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left h).symm.subset

lemma augment (e : Expansion A d r b L) (x : ind A d b L J X) (y : ind A d b L J Y)
    (lt : X.card < Y.card) : ∃ v ∈ Y, v ∉ X ∧ ind A d b L J (insert v X) := by
  obtain ⟨K,hK,hm⟩ := largest e x
  have l : (unionOf A K \ X).card ≤ (unionOf A K \ Y).card := hK.2.ge.trans (y.2 _ hK.1)
  have more : ¬ Y ⊆ unionOf A K ∪ X := by
    intro h
    have h1 := card_le_card (union_subset subset_union_left h : unionOf A K ∪ Y ⊆ unionOf A K ∪ X)
    rw [← card_sdiff_add_card,← card_sdiff_add_card] at h1
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp more
  simp only [mem_union,not_or] at hv'
  refine ⟨v,hv,hv'.2, ?_, ?_⟩
  · rw [card_insert_of_notMem hv'.2]
    exact lt.trans_le y.1
  intro H hH
  rcases (x.2 H hH).eq_or_lt with h|h
  · have out : v ∉ unionOf A H := by
      intro hi
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hi
      exact hv'.1 (mem_biUnion.mpr ⟨i,hm H ⟨hH,h⟩ hi,hv⟩)
    rw [h]
    apply card_le_card
    intro w hw
    simp only [mem_sdiff,mem_insert] at *
    grind
  · have hl : unionOf A H \ X ⊆ insert v (unionOf A H \ insert v X) := by
      intro w hw
      simp only [mem_sdiff,mem_insert] at *
      grind
    have hb := (card_le_card hl).trans (card_insert_le _ _)
    omega

omit [DecidableEq I] in
lemma small_ind (e : Expansion A d r b L) (J : Finset I) (hx : X.card ≤ r) :
    ind A d b L J X := by
  refine ⟨hx.trans (by have := e.diff; omega), fun K hK => ?_⟩
  have c := card_le_card_sdiff_add_card (s := unionOf A K) (t := X)
  by_cases h : K.card = 0
  · simp [h]
  by_cases h1 : K.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h1
    simp only [unionOf,singleton_biUnion,e.size,card_singleton,Nat.mul_one] at *
    have := e.diff
    omega
  have a := e.expand K (Nat.le_succ_of_le hK.2)
  have g := Nat.mul_le_mul_left r (show 2 ≤ K.card by omega)
  omega

lemma high_ind (e : Expansion A d r b L) {j} (hj : j ∉ J) :
    ind A d b L J (A j) := by
  refine ⟨(e.size j).le,fun K hK => ?_⟩
  by_cases h : K.card = 0
  · simp [h]
  have out : j ∉ K := fun g => hj (hK.1 g)
  have a := e.expand (insert j K) (by rw [card_insert_of_notMem out];exact Nat.succ_le_succ hK.2)
  have eq : (unionOf A (insert j K)).card = (unionOf A K \ A j).card + d := by
    rw [← e.size j,card_sdiff_add_card,union_comm]
    simp [unionOf,biUnion_insert]
  rw [eq,card_insert_of_notMem out,Nat.mul_add b,Nat.mul_add r] at a
  have r1 := Nat.mul_le_mul_left r (show 1 ≤ K.card by omega)
  have := e.diff
  simp only [Nat.mul_one] at *
  omega

/-- Every designation of low indices is realized by an actual Mathlib matroid.
    The input expansion condition concerns at most L+1 indices. -/
theorem independent_labels (e : Expansion A d r b L) (J : Finset I) [Fintype V] :
    ∃ M : Matroid V, M.E = Set.univ ∧
      ∀ j, M.eRk (A j : Set V) = ((if j ∈ J then r else d : ℕ) : ℕ∞) := by
  classical
  have he : ind A d b L J ∅ := small_ind e J (by simp)
  have hsub : ∀ ⦃X Y⦄, ind A d b L J Y → X ⊆ Y → ind A d b L J X := by
    intro X Y hy h
    refine ⟨(card_le_card h).trans hy.1, fun K hK => (hy.2 K hK).trans (card_le_card ?_)⟩
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun hx => (mem_sdiff.mp hv).2 (h hx)⟩
  let N := IndepMatroid.ofFinset Set.univ (ind A d b L J) he hsub
    (fun _ _ => augment e) (fun _ _ => Set.subset_univ _)
  let M := N.matroid
  have spec (X : Finset V) : M.Indep (X : Set V) ↔ ind A d b L J X :=
    IndepMatroid.matroid_indep_iff.trans (IndepMatroid.ofFinset_indep ..)
  refine ⟨M,rfl,fun j => ?_⟩
  split
  · rename_i hj
    apply le_antisymm
    · rw [Matroid.eRk_le_iff]
      intro U hU hI
      let X := U.toFinset
      have eq : (X : Set V) = U := Set.coe_toFinset _
      rw [← eq] at hU hI ⊢
      have hi := (spec X).mp hI
      have hL : 1 ≤ L := by
        by_contra! h
        have l := e.length
        rw [show L = 0 by omega,Nat.mul_zero] at l
        have := e.diff
        have := e.pos
        omega
      have hb := hi.2 {j} ⟨singleton_subset_iff.mpr hj,by simpa using hL⟩
      have hh := card_sdiff_add_card_eq_card (show X ⊆ A j from coe_subset.mp hU)
      simp [unionOf] at hb
      rw [e.size] at hh
      have := e.diff
      have hxr : X.card ≤ r := by omega
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hxr
    · obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (s := A j)
        (show r ≤ (A j).card by rw [e.size];have := e.diff;omega)
      exact Matroid.le_eRk_iff.mpr ⟨X,coe_subset.mpr hx,(spec X).mpr (small_ind e J hc.le),by simp [hc]⟩
  · rename_i hj
    rw [((spec (A j)).mpr (high_ind e hj)).eRk_eq_encard]
    simp [e.size]

end Cube.Labels
