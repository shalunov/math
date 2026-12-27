import ConePlayTree824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
open Syntax Run Relative
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {q : Program M.toSets} {n : N M} {side : Bool} {x y : Real M}

include h
theorem scan (pr : program q) (w : lines q side) (x y : Real M) (n : N M) :
    atFour q (binary (IU823FO.join y x)) n 3 0 (S (ev (limit side n))) (ev (node x (limit side n))) 0 := by
  let u := binary (IU823FO.join y x)
  have ru : real M.toSets u := bit_graph_real h _
  have e (i : N M) : M.app u (S (ev i)).v = (bit x i).v :=
    (bit_graph_read h _ _).trans (congrArg N.v (join_spec y x i).2)
  have a : ∀ i j, plus i j = limit side n →
      atFour q u n 3 j (S (ev i)) (ev (node x i)) 0 := by
    refine D.ind (r:=fun i => ∀ j, plus i j = limit side n →
      atFour q u n 3 j (S (ev i)) (ev (node x i)) 0) ?_ ?_ ?_
    · apply D.allN
      let i := (Num.norm (V.root M)).up
      let j := Num.norm (V.last (base M))
      let v := nodeD (RV.const x) i
      exact ((i.add j).eq (Num.const _)).imp
        (atFourD h pr ru n 3 j (i.add i).s (v.add v) (Num.const _))
    · intro j g
      rw [zp] at g
      rw [g,ev0,node0]
      exact start h w u n
    intro i ih j eq
    rw [sp,← ps] at eq
    have t := dec h (w 3 (by decide)) (by simp [reg]) (ih (S j) eq) j rfl
    have r := double h pr ru w t
    have g : atFour q u n 12 j (S (ev i)) (ev (node x (S i))) 0 := by
      rw [nodeS]
      rcases bits x i with b|b
      · rw [b,p0]
        exact ask h (w 9 (by decide)) (by simp [reg]) r 12 (.inr ⟨(e i).trans (congrArg N.v b),rfl⟩)
      · rw [b,show (1 : N M) = S 0 from rfl,ps,p0,evS]
        have f := ask h (w 9 (by decide)) (by simp [reg]) r 10 (.inl ⟨(e i).trans (congrArg N.v b),rfl⟩)
        exact inc h (w 11 (by decide)) (by simp [reg]) (inc h (w 10 (by decide)) (by simp [reg]) f)
    rw [evS]
    exact inc h (w 13 (by decide)) (by simp [reg]) (inc h (w 12 (by decide)) (by simp [reg]) g)
  exact a _ _ (p0 _)

omit h in
theorem halt {v : M.obj} {b c d : N M} (r : atFour q v n 17 (bit x n) b c d)
    (exit : ¬ M.mem (num M 17) q.len)
    (e : M.app (binary x) n.v = (bit x n).v) : run q (binary x) v n.v := by
  obtain ⟨_,⟨k,P,R,t,m,u,l,⟨c',d',e'⟩,s,pc,z⟩,_,p,_,_⟩ := r
  exact ⟨k,P,R,_,t,m,u,l,c',d',e',s,by rw [pc]; exact exit,by rw [z]; exact p.trans e.symm⟩

theorem table_read (side : Bool) (x y z : Real M)
    (f : ∀ n, bit y (node x (limit side n)) = bit z n) :
    tle M.toSets (binary z) (binary (IU823FO.join y x)) := by
  obtain ⟨q,pr,t,w⟩ := fixed_program h op (reg side) (yes side) no 17
  refine ⟨_,_,_,_,_,pr.1,pr.2.1,pr.2.2.1,pr.2.2.2.1,pr.2.2.2.2,?_⟩
  intro i oi
  let n : N M := ⟨i,oi⟩
  let u := binary (IU823FO.join y x)
  have b : M.app u (ev (node x (limit side n))).v = (bit z n).v :=
    (bit_graph_read h _ _).trans (congrArg N.v ((join_spec y x _).1.trans (f n)))
  have r := stop h (w 3 (by decide)) (by simp [reg]) (scan h pr (side:=side) w x y n) rfl
  refine halt (n:=n) (b:=S (ev (limit side n))) (c:=ev (node x (limit side n))) (d:=0)
    ?_ t (bit_graph_read h z n)
  rcases bits z n with e|e
  · rw [e]
    exact ask h (w 15 (by decide)) (by simp [reg]) r 17 (.inr ⟨b.trans (congrArg N.v e),rfl⟩)
  · rw [e]
    exact inc h (w 16 (by decide)) (by simp [reg]) (ask h (w 15 (by decide)) (by simp [reg]) r 16
      (.inl ⟨b.trans (congrArg N.v e),rfl⟩))
end Brief824.Degree.ConeMachine
