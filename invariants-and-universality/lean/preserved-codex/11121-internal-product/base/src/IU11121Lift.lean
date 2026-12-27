import IU11121Term
/-! Closure of first-order predicates under the term operations. -/
set_option maxHeartbeats 18000000
set_option maxRecDepth 4000
open IU16410 IU16410.ZFCModel IU11121.InternalTree IU11121.Measured
namespace IU11121.Extension
variable {V : ZFCModel.{0}}

theorem tOne (V : ZFCModel.{0}) : Term V (fun _ => V.one) := tSucc (tEmpty V)
theorem tTwo (V : ZFCModel.{0}) : Term V (fun _ => V.two) := tSucc (tOne V)
theorem dKind (V : ZFCModel.{0}) (d e : Kind) : V.D (fun _ => d = e) := by
  by_cases eq : d = e
  · exact (D.equal V 0 0).congr fun _ => iff_of_true rfl eq
  · exact (D.equal V 0 0).neg.congr fun _ => iff_of_false (fun n => n rfl) eq
theorem liftatom {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => V.mem (t0 e) (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ V.mem x0 x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact D.atom V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem lifteq {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => (t0 e) = (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ x0 = x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact D.equal V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftgraph {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => V.Map (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ V.Map x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact D.graph V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftsub {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => V.sub (t0 e) (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ V.sub x0 x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact D.sub V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftequi {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => V.Equinum (t0 e) (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ V.Equinum x0 x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact D.equi V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftatMost {t0 t1 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) :
    V.D (fun e => V.AtMost (t0 e) (t1 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ V.AtMost x0 x1) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    exact D.atMost V 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]

theorem liftatPair {t0 t1 t2 : (Nat → V.obj) → V.obj}
    (h0 : Term V t0) (h1 : Term V t1) (h2 : Term V t2) :
    V.D (fun e => V.atPair (t0 e) (t1 e) (t2 e)) := by
  have z : V.D (fun e => ∃ x0, x0 = t0 e ∧ ∃ x1, x1 = t1 e ∧ ∃ x2, x2 = t2 e ∧ V.atPair x0 x1 x2) := by
    apply D.some
    apply D.both (h0 1 0)
    apply D.some
    apply D.both (h1 2 0)
    apply D.some
    apply D.both (h2 3 0)
    exact D.atPair V 2 1 0
  exact z.congr fun _ => by simp only [exists_eq_left]


macro "treeCode" h:term : tactic => `(tactic|
  repeat' first | apply D.atom |
                 apply D.equal |
                 apply D.sub |
                 apply D.atPair |
                 apply D.graph |
                 apply D.equi |
                 apply D.atMost |
                 apply D.orderedEq |
                 apply D.succEq |
                 apply D.both |
                 apply D.either |
                 apply D.iff |
                 apply D.neg |
                 apply D.imp |
                 apply D.some |
                 apply D.every |
                 apply tIndex |
                 apply tEmpty |
                 apply tOmega |
                 apply tOne |
                 apply tTwo |
                 apply tNumeral |
                 apply tApp $h |
                 apply tOrdered |
                 apply tSucc |
                 apply tArity $h |
                 apply dKind |
                 apply liftatom |
                 apply lifteq |
                 apply liftgraph |
                 apply liftsub |
                 apply liftequi |
                 apply liftatMost |
    apply liftatPair)


theorem codeNode (std : StandardApp V) (d : Kind) (n s k : Nat) :
    V.D (fun e => InternalTree.Node V.toSets d (e n) (e s) (e k)) := by
  unfold InternalTree.Node
  treeCode std

theorem codeCell (std : StandardApp V) (p s k n g P : Nat) :
    V.D (fun e => Cell V.toSets (e p) (e s) (e k) (e n) (e g) (e P)) := by
  unfold Cell
  treeCode std

end IU11121.Extension
