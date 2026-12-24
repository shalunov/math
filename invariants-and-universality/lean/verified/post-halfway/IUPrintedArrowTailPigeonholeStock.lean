import IUPrintedArrowHeightHeadStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem arrow_tail_ceil_pos {n p : ℕ} (hn : 0<n) (hp : 0<p) :
    0<arrowNatCeil n p := by
  by_contra! hh
  have z : arrowNatCeil n p=0 := Nat.eq_zero_of_le_zero hh
  have H := (arrowNatCeil_spec n p hp).1
  rw [z,mul_zero] at H
  omega

theorem arrow_tail_pigeonhole_numeric {n p : ℕ} (hp : 2≤p) (hn : 0<n) (guard : Bool)
    (hg : guard=false→n%p≠1) :
    p*(arrowNatCeil n p-1)<n-(if guard then 0 else 1) := by
  have hP : 0<p := by omega
  have hm := arrow_tail_ceil_pos hn hP
  cases h : guard with
  | true =>
    simp only [ite_true,Nat.sub_zero]
    exact (arrowNatCeil_spec n p hP).2 (arrowNatCeil n p-1) (by omega)
  | false =>
    have hN := Nat.div_add_mod n p
    have hR := hg h
    simp only [Bool.false_eq_true,ite_false]
    rw [arrowNatCeil] at *
    by_cases hz : n%p=0
    · simp only [hz,ite_true] at hm ⊢
      have ht : p*(n/p-1)+p=p*(n/p) := by
        rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤n/p)]
      omega
    · simp only [ite_eq_right hz,Nat.add_sub_cancel] 
      omega

theorem arrow_finite_pigeonhole {n p m : ℕ} (_hp : 0<p) (_hm : 0<m)
    (hBound : p*(m-1)<n) (f : Fin n→Fin p) :
    ∃ s,∃ g : Fin m ↪o Fin n,∀ j,f (g j)=s := by
  let C (s : Fin p) := Finset.univ.filter (fun j=>f j=s)
  have sum : ∑ s : Fin p,(C s).card=n := by
    have hc (s : Fin p) : (C s).card=∑ j : Fin n, if f j=s then 1 else 0 := by
      exact Finset.card_filter _ _
    simp_rw [hc]
    rw [Finset.sum_comm]
    simp
  have has : ∃ s, m≤(C s).card := by
    by_contra! z
    have hlo (s : Fin p) : (C s).card≤m-1 := Nat.le_sub_one_of_lt (z s)
    have bound : (∑ s : Fin p,(C s).card)≤(∑ _ : Fin p,(m-1)) := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin p))) (fun s _=>hlo s)
    rw [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at bound
    omega
  obtain ⟨s,hs⟩ := has
  let g : Fin m↪o Fin n :=
    (Fin.castLEOrderEmb hs).trans ((C s).orderEmbOfFin rfl)
  refine ⟨s,g,fun j=>?_⟩
  have memb := ((C s).orderIsoOfFin rfl (Fin.castLE hs j)).2
  exact (Finset.mem_filter.mp memb).2

theorem arrow_tail_slots {n p : ℕ} (hn : 0<n) (hp : 2≤p) (retainZero : Bool)
    (hg : retainZero=false→n%p≠1) (f : Fin n→Fin p) :
    ∃ s,∃ g : Fin (arrowNatCeil n p) ↪o Fin n,
      (∀ j,f (g j)=s) ∧ (retainZero=false→∀ j,0<(g j).1) := by
  have hP : 0<p := by omega
  let o : ℕ := if retainZero then 0 else 1
  have ho : o≤n := by
    unfold o
    split <;> omega
  let i (j : Fin (n-o)) : Fin n := ⟨j.1+o,by omega⟩
  have hi : StrictMono i := fun x y h=>Nat.add_lt_add_right h o
  obtain ⟨s,k,hk⟩ := arrow_finite_pigeonhole hP (arrow_tail_ceil_pos hn hP)
    (arrow_tail_pigeonhole_numeric hp hn retainZero hg) (f ∘ i)
  let g : Fin (arrowNatCeil n p) ↪o Fin n := k.trans (OrderEmbedding.ofStrictMono i hi)
  refine ⟨s,g,hk,fun h j=>?_⟩
  change 0<(k j).1+o
  simp [o,h]

end
end InvariantsUniversality.Chapter4.Interval.DegreeOrdinal
#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.arrow_tail_slots
