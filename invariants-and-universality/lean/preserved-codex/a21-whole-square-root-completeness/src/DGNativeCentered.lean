import DGNativeRotationRigid
import DDTriple
namespace ToralAbC.Nested.DualGauge
open Symbolic Decoration
open Descent.Shift

private theorem occurs_read_nat {x : Tape Letter} {w : List Letter} {A : ℤ}
    (h : occurs x A w) (i : Nat) (hi : i<w.length) :
    x (A+i) = cyclic w i := by
  have hh := h i hi
  have hI : (i:ℤ) % (w.length:ℤ) = i := Int.emod_eq_of_lt (by omega) (by omega)
  rw [cyclic,hI,Int.toNat_natCast,hh,Option.getD_some]

private theorem triple_read {x : Tape Letter} {w : List Letter} {A z : ℤ} {q : Nat}
    (hw : w.length=q) (h : Paired.triple x A w q)
    (hlo : A-q ≤ z) (hhi : z<A+2*(q:ℤ)) :
    x z = cyclic w (z-A) := by
  by_cases h₁ : z<A
  · let u := (z-(A-q)).toNat
    have hu : (u:ℤ)=z-(A-q) := Int.toNat_of_nonneg (by omega)
    have hus : u<w.length := by omega
    have hr := occurs_read_nat h.1 u hus
    rw [hu,show A-q+(z-(A-q))=z by omega] at hr
    unfold cyclic at hr ⊢
    rw [hw,show z-(A-q)=z-A+q by omega,Int.add_emod_right] at hr
    simpa only [hw] using hr
  · by_cases h₂ : z<A+q
    · let u := (z-A).toNat
      have hu : (u:ℤ)=z-A := Int.toNat_of_nonneg (by omega)
      have hus : u<w.length := by omega
      have hr := occurs_read_nat h.2.1 u hus
      rwa [hu,show A+(z-A)=z by omega] at hr
    · let u := (z-(A+q)).toNat
      have hu : (u:ℤ)=z-(A+q) := Int.toNat_of_nonneg (by omega)
      have hus : u<w.length := by omega
      have hr := occurs_read_nat h.2.2 u hus
      rw [hu,show A+q+(z-(A+q))=z by omega] at hr
      unfold cyclic at hr ⊢
      rw [hw,show z-(A+q)=z-A-q by omega,Int.sub_emod_right] at hr
      simpa only [hw] using hr

theorem centered_rigid (T : Trees) (e : Tolerances) (n : Nat)
    (hq : 2 ≤ (angleAt T e n).q) (j k : Variable.Row T (n+1))
    (x : Tape Letter) (A B : ℤ)
    (hA : A ≤ 0 ∧ 0 < A+(angleAt T e (n+1)).q)
    (hB : B ≤ 0 ∧ 0 < B+(angleAt T e (n+1)).q)
    (hj : Paired.triple x A (twisted T e (n+1) j) (angleAt T e (n+1)).q)
    (hk : Paired.triple x B (twisted T e (n+1) k) (angleAt T e (n+1)).q) :
    A=B ∧ j=k := by
  let w := twisted T e (n+1) j
  let v := twisted T e (n+1) k
  let Q := (angleAt T e (n+1)).q
  let d := ((B-A)%(Q:ℤ)).toNat
  have hQ := (angleAt T e (n+1)).pos
  have hw : w.length=Q := size_twisted T e (n+1) j
  have hv : v.length=Q := size_twisted T e (n+1) k
  have hd : (d:ℤ) = (B-A)%(Q:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hD : d<Q := by have hh := Int.emod_lt_of_pos (B-A) (by omega : 0<(Q:ℤ)); omega
  have hp : w.rotate d=v := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i<Q
    · have h₁ := hk.2.1 i (by rwa [hv])
      have hp := triple_read hw hj (z := B+(i:ℤ)) (by omega) (by omega)
      have hmod : (d+(i:ℤ)) % (Q:ℤ) = (B+(i:ℤ)-A) % (Q:ℤ) := by
        rw [hd,Int.emod_add_emod]
        congr 1
        omega
      have hm : ((i+d)%Q : ℕ) = ((B+(i:ℤ)-A)%(Q:ℤ)).toNat := by
        rw [← hmod,add_comm (d:ℤ),← Int.natCast_add,← Int.natCast_mod,Int.toNat_natCast]
      have hLt : (i+d)%Q < w.length := by rw [hw]; exact Nat.mod_lt _ hQ
      rw [List.getElem?_rotate (by rwa [hw]),hw,h₁,hp,cyclic,hw,← hm,
        List.getElem?_eq_getElem hLt, Option.getD_some]
    · rw [List.getElem?_eq_none (by rw [List.length_rotate,hw]; omega),
        List.getElem?_eq_none (by rw [hv]; omega)]
  obtain ⟨hd0,hjk⟩ := twisted_rotation_rigid T e n hq j k d (by rwa [hw]) hp
  rw [hd0,Int.natCast_zero] at hd
  have hb : -(Q:ℤ)<B-A ∧ B-A<Q := by omega
  by_cases hn : 0 ≤ B-A
  · rw [Int.emod_eq_of_lt hn hb.2] at hd
    exact ⟨by omega,hjk⟩
  · have hzero : (B-A+Q)%(Q:ℤ)=0 := by rw [Int.add_emod_right,← hd]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hzero
    exact ⟨by omega,hjk⟩
theorem later_q_ge_two (T : Trees) (e : Tolerances) (n : Nat) :
    2 ≤ (angleAt T e (n+1)).q := by
  let a := angleAt T e n
  have hk : 0 < (actual T e n).k := by
    change 0 < Twist.blocks n a.q * (actual T e n).c.val
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) a.pos) (actual T e n).c.property
  rw [next_q]
  exact Nat.le_trans (at_least_two T e n)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hk)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ a.pos) (Nat.le_mul_of_pos_right _ a.pos)))

theorem centered_position_and_row_unique (T : Trees) (e : Tolerances) (n : Nat)
    (x : Tape Letter) (p r : ℤ × Variable.Row T (n+2))
    (hp : p.1 ≤ 0 ∧ 0 < p.1+(angleAt T e (n+2)).q ∧
      Paired.triple x p.1 (twisted T e (n+2) p.2) (angleAt T e (n+2)).q)
    (hr : r.1 ≤ 0 ∧ 0 < r.1+(angleAt T e (n+2)).q ∧
      Paired.triple x r.1 (twisted T e (n+2) r.2) (angleAt T e (n+2)).q) :
    p=r := by
  have h := centered_rigid T e (n+1) (later_q_ge_two T e n) p.2 r.2 x p.1 r.1
    ⟨hp.1,hp.2.1⟩ ⟨hr.1,hr.2.1⟩ hp.2.2 hr.2.2
  exact Prod.ext h.1 h.2
end ToralAbC.Nested.DualGauge
