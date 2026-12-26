import IU892CutSums
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO IU821FO
variable {M : Model.{u}} {a b : N M}
theorem times_right (a b c : N M) :
    times a (plus b c) = plus (times a b) (times a c) := by
  rw [times_comm,times_plus,times_comm b,times_comm c]

theorem times_le (c : N M) (h : a ≤ b) : times a c ≤ times b c := by
  rw [times_comm a,times_comm b]
  apply D.ind (r:=fun i => times i a ≤ times i b) _ _ _ c
  · apply Num.le <;> apply timesD <;> fd
  · rw [time_zero,time_zero]; exact refl _
  · intro i g; rw [time_succ,time_succ]; exact sum_mono g h

theorem times_lt {c : N M} (p : 0 < c) (h : a < b) : times a c < times b c := by
  rcases casesN c with rfl|⟨n,rfl⟩
  · exact (lt0 _ p).elim
  rw [times_flip,times_flip]
  exact llt (monoL a (times_le n (.inr h))) (strictR _ h)

theorem time_pos (p : 0 < a) (q : 0 < b) : 0 < times a b := by
  have t := times_lt q p
  rw [time_zero] at t
  exact t

theorem times_rotate (a b c : N M) :
    times (times a b) c = times (times a c) b := by
  rw [times_assoc,times_assoc, times_comm b]

theorem time_cross {i j k l m n : N M} (j0 : 0 < j)
    (h : times i l ≤ times k j) (q : times k n < times m l) :
    times i n < times m j := by
  have t := llt (times_le n h) (show times (times k j) n < times (times m l) j by
    rw [times_rotate k]; exact times_lt j0 q)
  rw [times_rotate i, times_rotate m] at t
  exact (split_lt _ _).resolve_right fun d => nlt (times_le l d) t
end
open IU.SmallTests
open IU823FO (N plus)
variable {X : Type u} [L.Structure X] {w c mu a : X}
variable (Z : ZF X) (hw : Omega w) (hm : Probability mu c w)
local notation "B" => native Z hw

include hm in
theorem pos_le {i j k l : N B} (j0 : 0 < j) (h : times i l ≤ times k j)
    (p : PositiveAt mu a k.v l.v) : PositiveAt mu a i.v j.v := by
  obtain ⟨r,g,t⟩ := p
  obtain ⟨_,_,_,H,_⟩ := hm
  have cut := H _ _ g
  obtain ⟨m,n,u,r'⟩ := cut.2.2 _ _ t
  obtain ⟨mw,nw,_⟩ := (cut.record u).1
  let M : N B := ⟨m,mw⟩
  let T : N B := ⟨n,nw⟩
  have cmp := time_cross j0 h ((rat_cmp Z hw k l M T).mp r')
  exact ⟨r,g,cut.2.1 _ _ _ _ (rat Z hw i j j0) u ((rat_cmp Z hw i j M T).mpr cmp)⟩

include hm in
theorem pos_scale (i j n : N B) (j0 : 0 < j) (n0 : 0 < n) :
    PositiveAt mu a (times i n).v (times j n).v ↔ PositiveAt mu a i.v j.v := by
  have eq : times i (times j n) = times (times i n) j := by
    rw [times_rotate i n j,times_assoc]
  exact ⟨pos_le Z hw hm j0 (.inl eq),pos_le Z hw hm (time_pos j0 n0) (.inl eq.symm)⟩

include hm in
theorem pos_down {i j k : N B} (j0 : 0 < j) (h : i ≤ k)
    (p : PositiveAt mu a k.v j.v) : PositiveAt mu a i.v j.v :=
  pos_le Z hw hm j0 (times_le j h) p

#print axioms pos_scale
end IU892Transfer
