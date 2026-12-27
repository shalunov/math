import DGNativeMarkerGrid
import ADOccurs
import Mathlib.Data.List.Rotate
namespace ToralAbC.Nested.DualGauge
open Symbolic Decoration
open Descent.Shift

theorem actual_frame_occurs (T : Trees) (e : Tolerances) (n : Nat)
    (j : Variable.Row T (n+1)) (x : Tape Letter) (A : ℤ)
    (h : occurs x A (twisted T e (n+1) j))
    (m : Fin (angleAt T e n).q)
    (d : Fin (Twist.blocks n (angleAt T e n).q))
    (u : Fin (actual T e n).c.val) :
    let a := angleAt T e n
    let c := (actual T e n).c.val
    let K := Twist.blocks n a.q
    let l := copies T e n
    occurs x (A + (↑(m.val*(K*c)+d.val*c+u.val) : ℤ)*(l*a.q))
      (block n a l m.val d.val (twisted T e n (fromSite T e n j (finProdFinEquiv (d,u))))) := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let K := Twist.blocks n a.q
  let f (m : Fin a.q) (d : Fin K) (u : Fin c) :=
    block n a l m.val d.val (twisted T e n (fromSite T e n j (finProdFinEquiv (d,u))))
  let F (m : Fin a.q) (d : Fin K) := cat (f m d)
  let G (m : Fin a.q) := cat (F m)
  have hsize (m : Fin a.q) (d : Fin K) (u : Fin c) :
      (f m d u).length = l*a.q :=
    block_length n a (at_least_two T e n) _ _ (size_twisted T e n _)
  have hF (m : Fin a.q) (d : Fin K) : (F m d).length = c*(l*a.q) :=
    cat_length (fun u => hsize m d u)
  have hG (m : Fin a.q) : (G m).length = K*(c*(l*a.q)) :=
    cat_length (fun d => hF m d)
  change occurs x A (cat G) at h
  have h₁ := cat_occurs hG h m
  have h₂ := cat_occurs (hF m) h₁ d
  have h₃ := cat_occurs (hsize m d) h₂ u
  change occurs x (A + (↑(m.val*(K*c)+d.val*c+u.val) : ℤ)*(l*a.q)) (f m d u)
  convert h₃ using 1
  push_cast
  ring
theorem twisted_rotated_frame_grid (T : Trees) (e : Tolerances) (n : Nat)
    (j k : Variable.Row T (n+1)) (i : Nat) (hi : i < (twisted T e (n+1) j).length)
    (h : (twisted T e (n+1) j).rotate i = twisted T e (n+1) k) :
    (copies T e n*(angleAt T e n).q) ∣ i := by
  let w := twisted T e (n+1) j
  have he : NativeMarkers.lastBreak isBegin (w.drop i) := by
    intro a ha
    rw [List.getLast?_drop,ite_eq_right (Nat.not_le_of_lt hi)] at ha
    exact terminal_begin_break (twisted_markers T e (n+1) j).1 a ha
  have hn : w.drop i ≠ [] := fun hz => (Nat.not_le_of_lt hi) (List.drop_eq_nil_iff.mp hz)
  have hR := (twisted_markers T e (n+1) k).2.2
  rw [← h,List.rotate_eq_drop_append_take hi.le,
    NativeMarkers.run_append _ _ _ (NativeMarkers.run_lt_of_lastBreak _ _ he hn)] at hR
  exact twisted_marker_grid T e n j i hR
theorem actual_frame_at (T : Trees) (e : Tolerances) (n : Nat)
    (j : Variable.Row T (n+1)) (x : Tape Letter) (A : ℤ)
    (h : occurs x A (twisted T e (n+1) j))
    (i : Nat)
    (hi : i < (angleAt T e n).q * Twist.blocks n (angleAt T e n).q * (actual T e n).c.val) :
    let a := angleAt T e n
    let c := (actual T e n).c.val
    let K := Twist.blocks n a.q
    let l := copies T e n
    ∃ w : List Letter, w ≠ [] ∧ terminalBase w ∧
      occurs x (A + (i:ℤ)*(l*a.q)) (block n a l ((i/c)/K) ((i/c)%K) w) := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let K := Twist.blocks n a.q
  have hc : 0 < c := (actual T e n).c.property
  have hK : 0 < K := by unfold K Twist.blocks; exact Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have hm : i/c/K<a.q := by
    apply (Nat.div_lt_iff_lt_mul hK).mpr
    exact (Nat.div_lt_iff_lt_mul hc).mpr hi
  let m : Fin a.q := ⟨i/c/K,hm⟩
  let d : Fin K := ⟨i/c%K,Nat.mod_lt _ hK⟩
  let u : Fin c := ⟨i%c,Nat.mod_lt _ hc⟩
  let w := twisted T e n (fromSite T e n j (finProdFinEquiv (d,u)))
  have he : m.val*(K*c)+d.val*c+u.val=i := by
    calc
      _ = ((i/c)%K+K*(i/c/K))*c+i%c := by dsimp [m,d,u]; ring
      _ = i := by
        rw [Nat.mod_add_div, Nat.mul_comm (i/c) c, Nat.add_comm]
        exact Nat.mod_add_div i c
  have h₀ : w ≠ [] := by
    intro he
    have hh := size_twisted T e n (fromSite T e n j (finProdFinEquiv (d,u)))
    change w.length = a.q at hh
    rw [he,List.length_nil] at hh
    exact a.pos.ne' hh.symm
  exact ⟨w, h₀, (twisted_markers T e n _).1, by
    have ht := actual_frame_occurs T e n j x A h m d u
    dsimp only at ht ⊢
    rwa [he] at ht⟩
end ToralAbC.Nested.DualGauge
