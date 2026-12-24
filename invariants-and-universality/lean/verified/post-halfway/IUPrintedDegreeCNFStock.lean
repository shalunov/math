import IUPrintedDegreeOmegaThinStock
import Mathlib.Data.List.TakeDrop

universe u
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000

def sums (E : List Ordinal.{u}) : Ordinal.{u} := (E.map fun e=>(ω : Ordinal.{u})^e).sum

def start (E : List Ordinal.{u}) (i : ℕ) : Ordinal.{u} := sums (E.take i)

theorem sums_append (E F : List Ordinal.{u}) : sums (E++F)=sums E+sums F := by
  simp [sums,List.sum_append]

theorem sums_cons (e : Ordinal.{u}) (E : List Ordinal.{u}) :
    sums (e::E)=(ω : Ordinal.{u})^e+sums E := rfl

theorem start_zero (E : List Ordinal.{u}) : start E 0=0 := rfl

theorem start_top (E : List Ordinal.{u}) : start E E.length=sums E := by simp [start]

theorem start_next (E : List Ordinal.{u}) (i : Fin E.length) :
    start E (i.1+1)=start E i.1+(ω : Ordinal.{u})^(E.get i) := by
  unfold start
  rw [←List.take_concat_get' E i.1 i.2]
  simp [sums]

theorem start_mono (E : List Ordinal.{u}) : Monotone (start E) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i<E.length
  · rw [start_next E ⟨i,h⟩]
    exact le_self_add
  · unfold start
    rw [List.take_of_length_le (by omega : E.length ≤ i),List.take_of_length_le (by omega : E.length ≤ i+1)]

theorem start_lt_next (E : List Ordinal.{u}) (i : Fin E.length) :
    start E i.1<start E (i.1+1) := by
  rw [start_next]
  simpa only [add_zero] using add_lt_add_right (opow_pos (E.get i) omega0_pos) (start E i.1)

theorem start_lt_of_nat_lt (E : List Ordinal.{u}) {i j : ℕ} (h : i<j) (hj : j≤E.length) :
    start E i<start E j :=
  (start_lt_next E ⟨i,h.trans_le hj⟩).trans_le (start_mono E (Nat.succ_le_iff.mpr h))

theorem sums_ge_mem {E : List Ordinal.{u}} {e : Ordinal.{u}} (he : e∈E) :
    (ω : Ordinal.{u})^e≤sums E := by
  induction E with
  | nil => cases he
  | cons d E ih =>
    rw [sums_cons]
    rcases List.mem_cons.mp he with rfl|h
    · exact le_self_add
    · exact (ih h).trans le_add_self

theorem sums_replicate (e : Ordinal.{u}) (n : ℕ) :
    sums (List.replicate n e)=(ω : Ordinal.{u})^e*(n : Ordinal.{u}) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [List.replicate_succ,sums_cons,ih]
    calc
      (ω : Ordinal.{u})^e+(ω : Ordinal.{u})^e*(n : Ordinal.{u}) =
          (ω : Ordinal.{u})^e*1+(ω : Ordinal.{u})^e*(n : Ordinal.{u}) := by rw [mul_one]
      _ = _ := by
        rw [←mul_add,Nat.cast_add_one]
        congr 1
        exact_mod_cast Nat.add_comm 1 n

/-- The literal expanded Cantor coefficients: strictly positive
exponents in weakly descending order, with the entire finite tail last. -/
structure DegreeCNF (a : Ordinal.{u}) where
  exponents : List Ordinal.{u}
  positive : ∀ e∈exponents,0<e
  descending : exponents.Pairwise (· ≥ ·)
  tail : ℕ
  height : sums exponents+(tail : Ordinal.{u})=a

theorem degreeCNF_exists (a : Ordinal.{u}) : Nonempty (DegreeCNF a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hsmall : a<ω
    · obtain ⟨n,e⟩ := Ordinal.lt_omega0.mp hsmall
      exact ⟨⟨[],by simp,by simp,n,by simpa [sums] using e.symm⟩⟩
    · let e := Ordinal.log ω a
      let l : Ordinal.{u} := ω^e
      have pos : 0<e := by
        apply Order.succ_le_iff.mp
        rw [Order.succ_eq_add_one,zero_add]
        apply (Ordinal.opow_le_iff_le_log one_lt_omega0 ((omega0_pos.trans_le (le_of_not_gt hsmall)).ne')).mp
        simpa only [Ordinal.opow_one] using le_of_not_gt hsmall
      have less : a%l<a :=
        Ordinal.mod_opow_log_lt_self ω ((omega0_pos.trans_le (le_of_not_gt hsmall)).ne')
      have hc : a/l<ω := Ordinal.div_opow_log_lt a one_lt_omega0
      obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp hc
      obtain ⟨F⟩ := ih _ less
      have hE (t : Ordinal.{u}) (ht : t∈F.exponents) : t≤e := by
        apply (Ordinal.opow_le_opow_iff_right one_lt_omega0).mp
        exact (sums_ge_mem ht).trans (le_self_add.trans_eq F.height)
          |>.trans (Ordinal.mod_lt a (Ordinal.opow_ne_zero e omega0_ne_zero)).le
      refine ⟨⟨List.replicate n e++F.exponents,?_,?_,F.tail,?_⟩⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht|ht
        · have H := (List.mem_replicate.mp ht).2
          exact H ▸ pos
        · exact F.positive t ht
      · rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),F.descending,?_⟩
        intro t ht v hv
        have H := (List.mem_replicate.mp ht).2
        exact H.symm ▸ hE v hv
      · rw [sums_append,sums_replicate,add_assoc,F.height,←hn,Ordinal.div_add_mod]

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.degreeCNF_exists
