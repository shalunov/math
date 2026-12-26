import IU642MarkerTree

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

/-- A common prefix and a common suffix contribute zero. The consecutive
middle interval contributes all its weight, using the same denominator. -/
theorem oneBand (x y : Real M) {d l k r : N M}
    (dl : d ≤ l) (lk : l ≤ k) (kr : k ≤ r)
    (prior : ∀ i, d ≤ i → i < l → bit x i = bit y i)
    (middle : ∀ i, l ≤ i → i < k → bit x i ≠ bit y i)
    (after : ∀ i, k ≤ i → i < r → bit x i = bit y i) :
    band x y d r * fac k = mass l k * fac r := by
  have a : band x y d k = mass l k := by
    apply inRange lk (P:=fun i => band x y d i = mass l i)
    · unfold mass; mdef
    · rw [bandZero x y dl prior,massInit]
    intro i il t ih
    rw [bandSucc,ite_eq_right (nlt (ll dl il)),delta,ite_eq_right (middle i il t),ih,massSucc il]
  apply inRange kr (P:=fun i => band x y d i * fac k = mass l k * fac i)
  · mdef
  · rw [a]
  intro i ki t ih
  rw [bandSucc,ite_eq_right (nlt (ll dl (ll lk ki))),delta,ite_eq_left (after i ki t),
    add_zero,mul_right_comm,ih,facS,mul_assoc]

variable {r : Real M}
theorem markerOutside (h : DenseTests r) (x y : Real M) {n i : N M}
    (lo' : ends r n ≤ i) (hi' : i < ends r (S n)) (w : ¬ region n (ends r n) i) :
    bit (markerMap r x) i = bit (markerMap r y) i := by
  rw [cellBit r x lo' hi' h,cellBit r y lo' hi' h]
  unfold cell
  split
  · rfl
  next e => rw [ite_eq_right (fun t => w ⟨le_of_not_gt e,t⟩),ite_eq_right (fun t => w ⟨le_of_not_gt e,t⟩)]

theorem markerInside (h : DenseTests r) (x : Real M) {n i : N M}
    (e : region n (ends r n) i) : bit (markerMap r x) i = bit x n := by
  have a := crossing_spec n (ends r n)
  have b := (suffixSize h n (ends r n)).2
  rw [← endsS h] at b
  rw [cellBit r x (ll a.1 e.1) (trans e.2 b) h,cell,ite_eq_right (nlt e.1),ite_eq_left e.2,bit_bool]

theorem markerEqual (h : DenseTests r) {x y : Real M} {n : N M} (e : bit x n = bit y n) :
    band (markerMap r x) (markerMap r y) (ends r n) (ends r (S n)) = 0 := by
  apply bandZero _ _ (le_of_lt ((markerTree r).2.2.2.1 n))
  intro i a b
  by_cases w : region n (ends r n) i
  · rw [markerInside h x w,markerInside h y w,e]
  exact markerOutside h x y a b w

theorem markerDifferent (h : DenseTests r) {x y : Real M} {n : N M} (e : bit x n ≠ bit y n) :
    let k := markerEnd n (ends r n)
    let l := markerStart n (ends r n)
    band (markerMap r x) (markerMap r y) (ends r n) (ends r (S n)) * fac k =
      mass l k * fac (ends r (S n)) := by
  have a := crossing_spec n (ends r n)
  have b := (suffixSize h n (ends r n)).2
  rw [← endsS h] at b
  apply oneBand _ _ a.1 (le_of_lt a.2.1) (le_of_lt b)
  · intro i il t
    exact markerOutside h x y il (trans t (trans a.2.1 b)) (fun w => nlt w.1 t)
  · intro i il t
    have p : region n (ends r n) i := ⟨il,t⟩
    rwa [markerInside h x p,markerInside h y p]
  · intro i il t
    exact markerOutside h x y (ll a.1 (ll (le_of_lt a.2.1) il)) t (fun w => nlt il w.2)

theorem markerInj (h : DenseTests r) {x y : Real M} (e : markerMap r x = markerMap r y) : x = y := by
  apply Real.by_bit
  intro n
  have p : region n (ends r n) (markerStart n (ends r n)) :=
    ⟨refl _,(crossing_spec n (ends r n)).2.1⟩
  rw [← markerInside h x p,← markerInside h y p,e]

theorem scaleMarker {b k f l a q : N M} (hk : 0 < k) (hf : 0 < f)
    (eq : b * k = l * f) (u : k ≤ l * a) (v : l * a < k * 2)
    (w : l * a * q < k * q + k * a) :
    f ≤ b * a ∧ b * a < f * 2 ∧ b * a * q < f * q + f * a := by
  constructor
  · apply (mul_le_mul_iff_left₀ hk).mp
    rw [mul_right_comm b a,eq,mul_right_comm l,mul_comm f k]
    exact mulMono u _
  constructor
  · apply (mul_lt_mul_iff_left₀ hk).mp
    rw [mul_right_comm b a,eq,mul_right_comm l]
    exact (mul_lt_mul_of_pos_right v hf).trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ hk).mp
  rw [mul_right_comm (b*a),mul_right_comm b a,eq]
  calc
    _ = l * a * q * f := by ring
    _ < (k * q + k * a) * f := mul_lt_mul_of_pos_right w hf
    _ = _ := by ring

theorem markerBounds (h : DenseTests r) {x y : Real M} {n : N M} (e : bit x n ≠ bit y n) :
    let b := band (markerMap r x) (markerMap r y) (ends r n) (ends r (S n))
    let f := fac (ends r (S n))
    let q := pow2 (S (S (S n)))
    f ≤ b * S n ∧ b * S n < f * 2 ∧ b * S n * q < f * q + f * S n := by
  obtain ⟨_,_,a,b,c⟩ := crossing_spec n (ends r n)
  exact scaleMarker (facPos _) (facPos _) (markerDifferent h e) a b c

theorem markerAccurate (h : DenseTests r) (n : N M) (x y : Real M) :
    Accuracy (ends r) n x y (markerMap r x) (markerMap r y) := by
  have p := mul_pos (facPos (ends r (S n))) (sPos n)
  unfold Accuracy
  simp only [mulDef,plusDef]
  by_cases e : bit x n = bit y n
  · simp only [markerEqual h e,zero_mul,ite_eq_left e,zero_add,and_self]
    exact p
  rw [ite_eq_right e]
  obtain ⟨u,_,v⟩ := markerBounds h e
  rw [powStep (S (S n)),mul_add,mul_add,add_assoc] at v
  have z := mulMono u (pow2 (S (S n)))
  rw [mulDef,mulDef] at z
  exact ⟨lt_of_add_lt_add_left (lt_of_le_of_lt (add_le_add_left z _) v),
    lt_of_le_of_lt z (by simpa using p)⟩
end IU823FO.CM642
