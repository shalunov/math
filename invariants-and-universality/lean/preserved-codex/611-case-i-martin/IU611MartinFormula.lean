import IU611MartinSyntax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

namespace Uniform
open IU611.F

def uVLaw (i f t : Nat) : Formula :=
  (.all (iffP (.mem 0 (t+1)) (ex (ex (conj (.mem 1 (i+3)) (conj (edge (f+3) 1 0) (sub 2 0)))))))

theorem uVLawH {ρ : Nat → M.obj} {i f t : Nat}  :
    Formula.holds M.mem ρ (uVLaw i f t) ↔ VLaw M (ρ i) (ρ f) (ρ t) := by
  simp only [uVLaw, F.allH, push, F.iffH, F.memH, F.exH, F.conjH, F.edgeH, F.subH, VLaw]

def uVStage (i t : Nat) : Formula :=
  (conj (ord i) (ex (conj (conj (graphOn 0 (i+1)) (.all (.imp (.mem 0 (i+2)) (ex (ex (conj (graphOn 1 2) (conj (sub 1 3) (conj (edge 3 2 0) (uVLaw 2 1 0))))))))) (uVLaw (i+1) 0 (t+1)))))

theorem uVStageH {ρ : Nat → M.obj} {i t : Nat}  :
    Formula.holds M.mem ρ (uVStage i t) ↔ VStage M (ρ i) (ρ t) := by
  simp only [uVStage, F.conjH, F.ordH, F.exH, push, F.graphOnH, F.allH, F.impH, F.memH, F.subH, F.edgeH, uVLawH, VStage, Rule.Value, Rule.Run, cum]

def uStacks (a b W : Nat) : Formula :=
  (.all (iffP (.mem 0 (b+1)) (func 0 (W+1) (a+1))))

theorem uStacksH {ρ : Nat → M.obj} {a b W : Nat} (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uStacks a b W) ↔ Stacks M (ρ a) (ρ b) := by
  simp only [uStacks, F.allH, push, F.iffH, F.memH, F.funcH, hW, Stacks]

def uPushes (x s t Z W : Nat) : Formula :=
  (conj (edge t Z x) (.all (.imp (.mem 0 (W+1)) (.all (.imp (next 0 1) (.all (.imp (edge (s+3) 2 0) (edge (t+3) 1 0))))))))

theorem uPushesH {ρ : Nat → M.obj} {x s t Z W : Nat} (hZ : ρ Z = M.empty) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uPushes x s t Z W) ↔ Pushes M (ρ x) (ρ s) (ρ t) := by
  simp only [uPushes, F.conjH, F.edgeH, F.allH, push, F.impH, F.memH, F.nextH, hZ, hW, Pushes]

def uNode (p t i j : Nat) : Formula :=
  (ex (conj (op 0 (i+1) (j+1)) (op (p+1) (t+1) 0)))

theorem uNodeH {ρ : Nat → M.obj} {p t i j : Nat}  :
    Formula.holds M.mem ρ (uNode p t i j) ↔ Node M (ρ p) (ρ t) (ρ i) (ρ j) := by
  simp only [uNode, F.exH, push, F.conjH, F.opH, Node]

def uAtom (b p v Z U W : Nat) : Formula :=
  (disj (conj (.eq p Z) (.eq v Z)) (ex (ex (conj (.mem 1 (W+2)) (conj (.mem 0 (W+2)) (disj (conj (uNode (p+2) (Z+2) 1 0) (.all (iffP (.mem 0 (v+3)) (conj (.mem 0 (b+3)) (ex (conj (edge 1 3 0) (edge 1 2 0))))))) (conj (uNode (p+2) (U+2) 1 0) (.all (iffP (.mem 0 (v+3)) (conj (.mem 0 (b+3)) (ex (ex (conj (edge 2 4 1) (conj (edge 2 3 0) (.mem 1 0)))))))))))))))

theorem uAtomH {ρ : Nat → M.obj} {b p v Z U W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uAtom b p v Z U W) ↔ Atom M (ρ b) (ρ p) (ρ v) := by
  simp only [uAtom, F.disjH, F.conjH, F.eqH, F.exH, push, F.memH, uNodeH, F.allH, F.iffH, F.edgeH, hZ, hU, hW, Atom]

def uImpl (b p v q w k h T : Nat) : Formula :=
  (conj (uNode p T q k) (.all (iffP (.mem 0 (v+1)) (conj (.mem 0 (b+1)) (.imp (.mem 0 (w+1)) (.mem 0 (h+1)))))))

theorem uImplH {ρ : Nat → M.obj} {b p v q w k h T : Nat} (hT : ρ T = M.two) :
    Formula.holds M.mem ρ (uImpl b p v q w k h T) ↔ Impl M (ρ b) (ρ p) (ρ v) (ρ q) (ρ w) (ρ k) (ρ h) := by
  simp only [uImpl, F.conjH, uNodeH, F.allH, push, F.iffH, F.memH, F.impH, hT, Impl]

def uForallN (a b p v q w Z W H : Nat) : Formula :=
  (conj (uNode p H q q) (.all (iffP (.mem 0 (v+1)) (conj (.mem 0 (b+1)) (.all (.imp (.mem 0 (a+2)) (.all (.imp (.mem 0 (b+3)) (.imp (uPushes 1 2 0 (Z+3) (W+3)) (.mem 0 (w+3)))))))))))

theorem uForallNH {ρ : Nat → M.obj} {a b p v q w Z W H : Nat} (hZ : ρ Z = M.empty) (hW : ρ W = M.omega) (hH : ρ H = (M.succ M.two)) :
    Formula.holds M.mem ρ (uForallN a b p v q w Z W H) ↔ ForallN M (ρ a) (ρ b) (ρ p) (ρ v) (ρ q) (ρ w) := by
  simp only [uForallN, F.conjH, uNodeH, F.allH, push, F.iffH, F.memH, F.impH, uPushesH, hZ, hW, hH, ForallN]

def uStep (a b u p v Z U T H W : Nat) : Formula :=
  (disj (uAtom b p v Z U W) (disj (ex (ex (ex (ex (conj (edge (u+4) 3 2) (conj (edge (u+4) 1 0) (uImpl (b+4) (p+4) (v+4) 3 2 1 0 (T+4)))))))) (ex (ex (conj (edge (u+2) 1 0) (uForallN (a+2) (b+2) (p+2) (v+2) 1 0 (Z+2) (W+2) (H+2)))))))

theorem uStepH {ρ : Nat → M.obj} {a b u p v Z U T H W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hT : ρ T = M.two) (hH : ρ H = (M.succ M.two)) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uStep a b u p v Z U T H W) ↔ Step M (ρ a) (ρ b) (ρ u) (ρ p) (ρ v) := by
  simp only [uStep, F.disjH, uAtomH, F.exH, push, F.conjH, F.edgeH, uImplH, uForallNH, hZ, hU, hT, hH, hW, Step]

def uClosedIn (a b t u Z U T H W : Nat) : Formula :=
  (.all (.all (.imp (edge (t+2) 1 0) (.imp (uStep (a+2) (b+2) (u+2) 1 0 (Z+2) (U+2) (T+2) (H+2) (W+2)) (edge (u+2) 1 0)))))

theorem uClosedInH {ρ : Nat → M.obj} {a b t u Z U T H W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hT : ρ T = M.two) (hH : ρ H = (M.succ M.two)) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uClosedIn a b t u Z U T H W) ↔ ClosedIn M (ρ a) (ρ b) (ρ t) (ρ u) := by
  simp only [uClosedIn, F.allH, push, F.impH, F.edgeH, uStepH, hZ, hU, hT, hH, hW, ClosedIn]

def uDerives (a b p v Z U T H W : Nat) : Formula :=
  (ex (conj (edge 0 (p+1) (v+1)) (.all (.imp (sub 0 1) (.imp (uClosedIn (a+2) (b+2) 1 0 (Z+2) (U+2) (T+2) (H+2) (W+2)) (edge 0 (p+2) (v+2)))))))

theorem uDerivesH {ρ : Nat → M.obj} {a b p v Z U T H W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hT : ρ T = M.two) (hH : ρ H = (M.succ M.two)) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uDerives a b p v Z U T H W) ↔ Derives M (ρ a) (ρ b) (ρ p) (ρ v) := by
  simp only [uDerives, F.exH, push, F.conjH, F.edgeH, F.allH, F.impH, F.subH, uClosedInH, hZ, hU, hT, hH, hW, Derives]

def uOrdList (n f : Nat) : Formula :=
  (conj (graphOn f n) (.all (.all (.imp (edge (f+2) 1 0) (ord 0)))))

theorem uOrdListH {ρ : Nat → M.obj} {n f : Nat}  :
    Formula.holds M.mem ρ (uOrdList n f) ↔ OrdList M (ρ n) (ρ f) := by
  simp only [uOrdList, F.conjH, F.graphOnH, F.allH, push, F.impH, F.edgeH, F.ordH, OrdList]

def uTail (u n f s W : Nat) : Formula :=
  (.all (.imp (.mem 0 (W+1)) (conj (.imp (.mem 0 (n+1)) (.all (.imp (edge (f+2) 1 0) (edge (s+2) 1 0)))) (.imp (neg (.mem 0 (n+1))) (edge (s+1) 0 (u+1))))))

theorem uTailH {ρ : Nat → M.obj} {u n f s W : Nat} (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uTail u n f s W) ↔ Tail M (ρ u) (ρ n) (ρ f) (ρ s) := by
  simp only [uTail, F.allH, push, F.impH, F.memH, F.conjH, F.edgeH, F.negH, hW, Tail]

def uRealizes (b v u a n f x Z W : Nat) : Formula :=
  (ex (ex (ex (ex (conj (.mem 3 (b+4)) (conj (.mem 2 (b+4)) (conj (.mem 1 (b+4)) (conj (.mem 0 (b+4)) (conj (uTail (u+4) (n+4) (f+4) 3 (W+4)) (conj (uPushes (a+4) 3 2 (Z+4) (W+4)) (conj (uPushes (u+4) 2 1 (Z+4) (W+4)) (conj (uPushes (x+4) 1 0 (Z+4) (W+4)) (.mem 0 (v+4))))))))))))))

theorem uRealizesH {ρ : Nat → M.obj} {b v u a n f x Z W : Nat} (hZ : ρ Z = M.empty) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uRealizes b v u a n f x Z W) ↔ Realizes M (ρ b) (ρ v) (ρ u) (ρ a) (ρ n) (ρ f) (ρ x) := by
  simp only [uRealizes, F.exH, push, F.conjH, F.memH, uTailH, uPushesH, hZ, hW, Realizes]

def uDefinesAt (u a i p n f x Z U T H W : Nat) : Formula :=
  (ex (ex (ex (conj (uVStage (i+3) 2) (conj (uStacks 2 1 (W+3)) (conj (uDerives 2 1 (p+3) 0 (Z+3) (U+3) (T+3) (H+3) (W+3)) (conj (.mem (n+3) (W+3)) (conj (uOrdList (n+3) (f+3)) (.all (iffP (uRealizes 2 1 (u+4) (a+4) (n+4) (f+4) 0 (Z+4) (W+4)) (.eq 0 (x+4))))))))))))

theorem uDefinesAtH {ρ : Nat → M.obj} {u a i p n f x Z U T H W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hT : ρ T = M.two) (hH : ρ H = (M.succ M.two)) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uDefinesAt u a i p n f x Z U T H W) ↔ DefinesAt M (ρ u) (ρ a) (ρ i) (ρ p) (ρ n) (ρ f) (ρ x) := by
  simp only [uDefinesAt, F.exH, push, F.conjH, uVStageH, uStacksH, uDerivesH, F.memH, uOrdListH, F.allH, F.iffH, uRealizesH, F.eqH, hZ, hU, hT, hH, hW, DefinesAt]

def uDescription (i p n f q : Nat) : Formula :=
  (ex (ex (conj (op 1 (n+2) (f+2)) (conj (op 0 (p+2) 1) (op (q+2) (i+2) 0)))))

theorem uDescriptionH {ρ : Nat → M.obj} {i p n f q : Nat}  :
    Formula.holds M.mem ρ (uDescription i p n f q) ↔ Description M (ρ i) (ρ p) (ρ n) (ρ f) (ρ q) := by
  simp only [uDescription, F.exH, push, F.conjH, F.opH, Description]

def uEvalOD (u a j x Z U T H W : Nat) : Formula :=
  (ex (ex (ex (ex (ex (conj (uInterpret (j+5) 4 (Z+5) (U+5)) (conj (uDescription 3 2 1 0 4) (uDefinesAt (u+5) (a+5) 3 2 1 0 (x+5) (Z+5) (U+5) (T+5) (H+5) (W+5)))))))))

theorem uEvalODH {ρ : Nat → M.obj} {u a j x Z U T H W : Nat} (hZ : ρ Z = M.empty) (hU : ρ U = M.one) (hT : ρ T = M.two) (hH : ρ H = (M.succ M.two)) (hW : ρ W = M.omega) :
    Formula.holds M.mem ρ (uEvalOD u a j x Z U T H W) ↔ EvalOD M (ρ u) (ρ a) (ρ j) (ρ x) := by
  simp only [uEvalOD, F.exH, push, F.conjH, uInterpretH, uDescriptionH, uDefinesAtH, hZ, hU, hT, hH, hW, EvalOD]

end Uniform

end IU611.Martin
