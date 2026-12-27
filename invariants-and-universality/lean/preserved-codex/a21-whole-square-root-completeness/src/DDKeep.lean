import DDAnchor

/-! Restrict the edge count to the much shorter centered comparison.
In particular the number of lost edge copies is independent of phase. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable {N l L : ℕ} {K : ℤ}

theorem band_core {D : Finset (Fin (N*l))} (hD : D ⊆ overlap (N*l) K) :
    ∃ W : Finset (Fin (N*l)), W ⊆ D ∧ W ⊆ coreTicks N l K ∧ D.card ≤ W.card + 6*N := by
  let W := D.filter fun i => centralCopy i ∧ centralCopy (reflectTick K i)
  let F := D.filter fun i => ¬centralCopy i
  let G := D.filter fun i => ¬centralCopy (reflectTick K i)
  let edge := Finset.univ.filter fun i : Fin (N*l) => ¬centralCopy i
  have hs : D ⊆ W ∪ (F ∪ G) := by
    intro i hi
    simp only [W,F,G,Finset.mem_union,Finset.mem_filter,hi,true_and]
    tauto
  have hf : F.card ≤ N*3 := (Finset.card_le_card
    (show F ⊆ edge from fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)).trans (edge_count N l)
  have hg : G.card ≤ N*3 := by
    refine le_trans ?_ (edge_count N l)
    apply Finset.card_le_card_of_injOn (reflectTick K)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i hi j hj he
      have ha := tick_sum (K:=K) (i:=i) (hD (Finset.mem_filter.mp hi).1)
      have hb := tick_sum (K:=K) (i:=j) (hD (Finset.mem_filter.mp hj).1)
      rw [he] at ha
      exact Fin.ext (by omega)
  have he := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le F G) W.card))
  refine ⟨W,Finset.filter_subset _ _,?_,by omega⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨hD (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩

variable {x y : Tape Letter} {C : Code Letter} {q : ℕ} {u v : ℤ} {δ : ℝ}

theorem band_keep (hq : 0 < q) (hd : 0 < δ) (hL : 24*N ≤ L) (hp : 0 < L)
    (hu : sheltered u q (N*l) L) (hv : sheltered v q (N*l) L)
    (hf : forecasts C x y (δ/1152)) :
    ∃ E : Finset (Fin (N*l)), E ⊆ coreTicks N l (pivot q u v) ∧
      L ≤ 2*E.card ∧ ∀ i ∈ E, acceptable C x y u q δ i.val := by
  obtain ⟨D,hD,hk,hf'⟩ := origin_band hq hu hv
  obtain ⟨W,hW,hw,hs⟩ := band_core hk
  let P (i : Fin (N*l)) := acceptable C x y u q δ i.val
  let F := W.filter (fun i => ¬P i)
  have hF : F ⊆ W := Finset.filter_subset _ _
  have hh := packed_budget hf (packed_mono hf' (hF.trans hW))
  rw [Nat.cast_zero,zero_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hh
  have he (i) (hi : i ∈ F) : q*δ ≤ ((wrong C x y (gridTime u q (N*l) i) q).card:ℝ) :=
    (lt_of_not_ge (show ¬acceptable C x y u q δ i.val from (Finset.mem_filter.mp hi).2)).le
  have hm := (Finset.sum_le_sum he).trans hh
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  have h₁ : 4*F.card ≤ L := by
    have hv' : (1:ℝ) ≤ L := by exact_mod_cast hp
    have hx : (4*(F.card:ℝ))*(q*δ) ≤ L*(q*δ) := by
      linarith only [hm,show 0 ≤ q*δ by positivity,mul_le_mul_of_nonneg_right hv' (show 0 ≤ q*δ by positivity)]
    exact_mod_cast le_of_mul_le_mul_right hx (by positivity)
  have h₂ : (W.filter P).card + F.card = W.card := Finset.card_filter_add_card_filter_not P
  exact ⟨W.filter P,(Finset.filter_subset _ _).trans hw,by omega,fun _ hi => (Finset.mem_filter.mp hi).2⟩

end ToralAbC.Nested.Descent.Shift.Paired
