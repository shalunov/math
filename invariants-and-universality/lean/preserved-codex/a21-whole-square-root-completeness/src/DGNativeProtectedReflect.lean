import DGNativeReflectedLaw
import DDTriple
namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift ToralAbC.Nested.Descent.Shift.Paired

theorem actual_protected_reflected_copy (n : Nat) (a : Angle) (l m d k z : Nat)
    (hm : m<a.q) (hd : d<Twist.blocks n a.q) (hk : 2 ≤ k) (hL : k+4 ≤ l)
    (hz : z<a.q) :
    let r := residue n a m d
    let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
    let X := a.q-r+k*a.q+z
    let Y := l*a.q-1-X
    let k' := if r=0 then l-3-k else l-2-k
    1 ≤ k' ∧ k'+3 ≤ l ∧ X<l*a.q ∧
      Y = a.q-s+k'*a.q+(a.q-1-z) := by
  dsimp only
  let r := residue n a m d
  let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
  let X := a.q-r+k*a.q+z
  change 1 ≤ (if r=0 then l-3-k else l-2-k) ∧
    (if r=0 then l-3-k else l-2-k)+3 ≤ l ∧ X<l*a.q ∧
    l*a.q-1-X = a.q-s+(if r=0 then l-3-k else l-2-k)*a.q+(a.q-1-z)
  have hq := a.pos
  have hX : X<l*a.q := by
    have ht := Nat.mul_le_mul_right a.q (show k+2≤l by omega)
    rw [Nat.add_mul] at ht
    dsimp [X]
    omega
  rcases actual_residue_pair n a m d hm hd with hh|hh
  · change r=0 ∧ s=0 at hh
    rw [ite_eq_left hh.1]
    have hsum : (l-3-k)*a.q+3*a.q+k*a.q=l*a.q := by
      have he : l-3-k+3+k=l := by omega
      calc
        _ = (l-3-k+3+k)*a.q := by ring
        _ = _ := by rw [he]
    refine ⟨by omega,by omega,hX,?_⟩
    dsimp only [X]
    rw [hh.1,hh.2,Nat.sub_zero]
    omega
  · change r+s=a.q at hh
    have hR : r ≠ 0 := by
      have hs : s<a.q := Nat.mod_lt _ a.pos
      omega
    rw [ite_eq_right hR]
    have hsum : (l-2-k)*a.q+2*a.q+k*a.q=l*a.q := by
      have he : l-2-k+2+k=l := by omega
      calc
        _ = (l-2-k+2+k)*a.q := by ring
        _ = _ := by rw [he]
    refine ⟨by omega,by omega,hX,?_⟩
    dsimp only [X]
    omega
theorem frame_copy_triple (n : Nat) (a : Angle) (l m d k : Nat)
    (w : List Letter) (hw : w.length=a.q)
    (hk : 1 ≤ k) (hL : k+3 ≤ l) (x : Tape Letter) (A : ℤ)
    (h : occurs x A (block n a l m d w)) :
    triple x (A+↑(a.q-residue n a m d)+↑k*a.q) w a.q := by
  rw [block] at h
  have hh := left_occurs (right_occurs h)
  rw [List.length_replicate] at hh
  have ht := block_triple hh hw (⟨k-1,by omega⟩ : Fin (l-3))
  convert ht using 1
  have hK : ((k-1 : Nat):ℤ) = (k:ℤ)-1 := by omega
  rw [hK]
  ring

theorem protected_pair_centered (n : Nat) (a : Angle) (l m d k z : Nat)
    (hm : m<a.q) (hd : d<Twist.blocks n a.q) (hk : 2 ≤ k) (hL : k+4 ≤ l)
    (hz : z<a.q) (u v : List Letter) (hu : u.length=a.q) (hv : v.length=a.q)
    (x y : Tape Letter) (A B : ℤ)
    (hx : occurs x A (block n a l m d u))
    (hy : occurs y B (block n a l (a.q-1-m) (Twist.blocks n a.q-1-d) v)) :
    let r := residue n a m d
    let X := a.q-r+k*a.q+z
    let Y := l*a.q-1-X
    centered (shiftTo x (A+(X:ℤ))) u a.q ∧ centered (shiftTo y (B+(Y:ℤ))) v a.q := by
  dsimp only
  let r := residue n a m d
  let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
  let X := a.q-r+k*a.q+z
  let Y := l*a.q-1-X
  let k' := if r=0 then l-3-k else l-2-k
  change centered (shiftTo x (A+(X:ℤ))) u a.q ∧ centered (shiftTo y (B+(Y:ℤ))) v a.q
  have hs := actual_protected_reflected_copy n a l m d k z hm hd hk hL hz
  have hs' : Y = a.q-s+k'*a.q+(a.q-1-z) := hs.2.2.2
  have h₁ := frame_copy_triple n a l m d k u hu (by omega) (by omega) x A hx
  have h₂ := frame_copy_triple n a l (a.q-1-m) (Twist.blocks n a.q-1-d) k' v hv
    hs.1 hs.2.1 y B hy
  constructor
  · apply triple_center h₁
    · dsimp [X]
      omega
    · dsimp [X]
      omega
  · apply triple_center h₂
    · rw [hs']
      change B+↑(a.q-s)+↑k'*a.q ≤ _
      omega
    · rw [hs']
      change _ < B+↑(a.q-s)+↑k'*a.q+a.q
      push_cast
      have hh : a.q-1-z<a.q := by omega
      omega
end ToralAbC.Symbolic.Decoration
