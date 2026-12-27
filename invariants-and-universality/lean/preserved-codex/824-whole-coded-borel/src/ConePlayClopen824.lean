import ConePlayLookup824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)

namespace ConeMachine.Lookup
open Syntax Run Relative
variable {q : Program M.toSets} {n : N M}

def packed (x y z : Real M) := binary (IU823FO.join (IU823FO.join y z) x)

include h
theorem stop_bit (x y z : Real M) (i : N M) :
    M.app (packed x y z) (four i).v = (bit y i).v :=
  (bit_graph_read h _ _).trans (congrArg N.v
    ((join_spec (IU823FO.join y z) x (ev i)).1.trans (join_spec y z i).1))

theorem out_bit (x y z : Real M) (i : N M) :
    M.app (packed x y z) (S (S (four i))).v = (bit z i).v := by
  rw [show S (S (four i)) = ev (S (ev i)) from (evS _).symm]
  exact (bit_graph_read h _ _).trans (congrArg N.v
    ((join_spec (IU823FO.join y z) x (S (ev i))).1.trans (join_spec y z i).2))

theorem scan_to (pr : program q) (w : assembled q) (x y z : Real M) (n m : N M)
    (stopAt : ∀ i, bit y (stamp x n i) = 1 ↔ i = m) :
    atFour q (packed x y z) n 27 0 (S (ev m)) (S (S (four (stamp x n m)))) 0 := by
  let u := packed x y z
  have ru : real M.toSets u := bit_graph_real h _
  have e (i : N M) : M.app u (S (ev i)).v = (bit x i).v :=
    (bit_graph_read h _ _).trans (congrArg N.v (join_spec (IU823FO.join y z) x i).2)
  have a : ∀ i, i ≤ m → atFour q u n 24 0 (S (ev i)) (four (stamp x n i)) 0 := by
    refine D.ind (r:=fun i => i ≤ m → atFour q u n 24 0 (S (ev i)) (four (stamp x n i)) 0) ?_ ?_ ?_
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp (atFourD h pr ru n 24 (Num.const _) (i.add i).s
        (fourD (stampD (RV.const _) (Num.const _) i)) (Num.const _))
    · intro _
      rw [ev0,stamp0]
      exact header h pr ru w n
    intro i ih l
    have lt := Sle.mp l
    have o := ih (le_of_lt lt)
    have b := (bits y (stamp x n i)).resolve_right (fun g => ne_of_lt lt ((stopAt i).mp g))
    have f := ask h (w 24 (by decide)) (by decide) o 4
      (.inr ⟨(stop_bit h x y z _).trans (congrArg N.v b),rfl⟩)
    have r := shift_digit h pr ru w f
    have r' := inc h (w 11 (by decide)) (by decide)
      (dec h (w 9 (by decide)) (by decide) r (ev i) rfl)
    have g : atFour q u n 17 0 (S (ev i)) (four (stamp x n (S i))) 0 := by
      rw [stampS]
      rcases bits x i with v|v
      · rw [v,p0]
        exact ask h (w 12 (by decide)) (by decide) r' 17 (.inr ⟨(e i).trans (congrArg N.v v),rfl⟩)
      · rw [v,show (1 : N M) = S 0 from rfl,ps,p0,fourS]
        have t := ask h (w 12 (by decide)) (by decide) r' 13 (.inl ⟨(e i).trans (congrArg N.v v),rfl⟩)
        exact inc h (w 16 (by decide)) (by decide) (inc h (w 15 (by decide)) (by decide)
          (inc h (w 14 (by decide)) (by decide) (inc h (w 13 (by decide)) (by decide) t)))
    rw [evS]
    exact inc h (w 18 (by decide)) (by decide) (inc h (w 17 (by decide)) (by decide) g)
  have final := ask h (w 24 (by decide)) (by decide) (a m (IU823FO.refl _)) 25
    (.inl ⟨(stop_bit h x y z _).trans (congrArg N.v ((stopAt m).mpr rfl)),rfl⟩)
  exact inc h (w 26 (by decide)) (by decide) (inc h (w 25 (by decide)) (by decide) final)

theorem lookup (x y z r : Real M) (f : ∀ n, ∃ m, (∀ i, bit y (stamp x n i) = 1 ↔ i = m) ∧
    bit z (stamp x n m) = bit r n) : tle M.toSets (binary r) (packed x y z) := by
  obtain ⟨q,pr,exit,w⟩ := fixed_program h opL regL yesL noL 29
  refine ⟨_,_,_,_,_,pr.1,pr.2.1,pr.2.2.1,pr.2.2.2.1,pr.2.2.2.2,?_⟩
  intro i oi
  let n : N M := ⟨i,oi⟩
  obtain ⟨m,e,v⟩ := f n
  have a := scan_to h pr w x y z n m e
  have b := (out_bit h x y z _).trans (congrArg N.v v)
  have t : atFour q (packed x y z) n 29 (bit r n) (S (ev m)) (S (S (four (stamp x n m)))) 0 := by
    rcases bits r n with g|g
    · rw [g]
      exact ask h (w 27 (by decide)) (by decide) a 29 (.inr ⟨b.trans (congrArg N.v g),rfl⟩)
    · rw [g]
      exact inc h (w 28 (by decide)) (by decide) (ask h (w 27 (by decide)) (by decide) a 28
        (.inl ⟨b.trans (congrArg N.v g),rfl⟩))
  obtain ⟨_,⟨k,P,R,t,m,u,l,⟨c',d',e'⟩,s,pc,j⟩,_,p,_,_⟩ := t
  exact ⟨k,P,R,_,t,m,u,l,c',d',e',s,by rw [pc]; exact exit,
    by rw [j]; exact p.trans (bit_graph_read h r n).symm⟩
end ConeMachine.Lookup

variable {B : Real M → Real M}
variable (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => B (x t)))
variable (l : ∀ i : N M, ∃ n, Local n (fun a => bit (B a) i = 1))
include h d l
/-- One internal oracle for every output coordinate and every input, with an
internal unbounded search for the clopen stopping depth of that coordinate. -/
theorem clopen_lookup :
    ∃ y : Real M, ∀ x : Real M, tle M.toSets (binary (B x)) (binary (IU823FO.join y x)) := by
  obtain ⟨y,z,t⟩ := ConeMachine.lookup_tables d l
  exact ⟨IU823FO.join y z,fun x => ConeMachine.Lookup.lookup h x y z (B x)
    (fun n => ⟨_,t x n⟩)⟩

theorem clopen_on_cone :
    ∃ b, real M.toSets b ∧ ∀ (x : Real M), tle M.toSets b (binary x) →
      tle M.toSets (binary (B x)) (binary x) := by
  obtain ⟨y,g⟩ := clopen_lookup h d l
  refine ⟨binary y,bit_graph_real h y,?_⟩
  intro x v
  obtain ⟨D,t,w⟩ := binary_weave h y x
  have a := bit_graph_real h x
  exact tle_trans h (bit_graph_real h _) w.1 a (g x) (weave_least h t w a v (tle_refl h a))
end Brief824.Degree
