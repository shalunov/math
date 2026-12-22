module
public import PfaffTwoComponents14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
variable {I J V:Type} {d m n:ℕ}
def stack {d:ℕ} : (m:ℕ)→(Fin m→V)→(Fin d→V)→Fin (d+m)→V
  | 0,_,P=>P
  | m+1,E,P=>Fin.cons (E 0) (stack m (fun i=>E i.succ) P)
structure Atom (I:Type) (n:ℕ) where
  tag : Bool
  arg : ParamPoly I n
  out : ParamPoly I n
def Atom.row (A:Atom I n) : TConstraint I n := .leaf A.tag A.arg A.out
def Atom.hit (A:Atom I n) (q:I→ℝ) (z:Space n) := readPoly A.out q z=value A.tag (readPoly A.arg q z)
def body (A:Fin m→Atom I (d+m)) (P:Fin d→ParamPoly I (d+m)) :=
  stack m (fun j=>(A j).row) (fun j=>TConstraint.polynomial (P j))
def RootBound (m:ℕ) := ∀ (I:Type) [Fintype I] (d:ℕ) (A:Fin m→Atom I (d+m)) (P:Fin d→ParamPoly I (d+m)),
  ∃K,∀q, Size (fun z=>(∀i,(A i).hit q z) ∧ (∀i,readPoly (P i) q z=0) ∧ readPoly (contact (body A P)) q z≠0) K
def lift (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) : Space (d+m) := Fin.append x (fun i=>value (e i) (x (j i)))
def source (z:Space (d+m)) : Space d := fun i=>z (i.castAdd m)
def target (z:Space (d+m)) : Space m := fun i=>z (i.natAdd d)
theorem source_lift (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) : source (lift e j x)=x := by unfold source lift;funext i;exact Fin.append_left _ _ _
theorem target_lift (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) : target (lift e j x)=fun i=>value (e i) (x (j i)) := by unfold target lift;funext i;exact Fin.append_right _ _ _
def Z (e:Fin m→Bool) (j:Fin m→Fin d) (P:J→ParamPoly I (d+m)) (q:I→ℝ) :=
  {x|∀i,readPoly (P i) q (lift e j x)=0}
def EqualityCover (m:ℕ) := ∀ (I J:Type) [Fintype I] [Fintype J] (d:ℕ) (e:Fin m→Bool) (j:Fin m→Fin d)
    (P:J→ParamPoly I (d+m)), ∃K,∀q,PieceCover K (Z e j P q)
theorem stack_apply_zero {d m:ℕ} (E:Fin (m+1)→V) (P:Fin d→V) : stack (m+1) E P 0=E 0 := rfl
theorem stack_apply_succ {d m:ℕ} (E:Fin (m+1)→V) (P:Fin d→V) (i:Fin (d+m)) :
    stack (m+1) E P i.succ=stack m (fun i=>E i.succ) P i := rfl
theorem all_stack {d m:ℕ} (E:Fin m→V) (P:Fin d→V) (Q:V→Prop) :
    (∀i,Q (stack m E P i)) ↔ (∀j,Q (E j)) ∧ ∀j,Q (P j) := by
  induction m with
  | zero=>exact ⟨fun h=>⟨fun i=>i.elim0,h⟩,fun h=>h.2⟩
  | succ m ih=>
    constructor
    · intro h
      obtain ⟨he,hp⟩ := (ih (fun i=>E i.succ)).mp (fun i=>h i.succ)
      refine ⟨?_,hp⟩
      intro i;cases i using Fin.cases with
      | zero=>exact h 0
      | succ i=>exact he i
    rintro ⟨h,p⟩ i
    cases i using Fin.cases with
    | zero=>exact h 0
    | succ i=>exact (ih (fun i=>E i.succ)).mpr ⟨fun i=>h i.succ,p⟩ i
theorem all_map {d m:ℕ} (E:Fin m→V) (P:Fin d→V) {W:Type} (f:V→W) :
    (fun i=>f (stack m E P i))=stack m (fun i=>f (E i)) (fun i=>f (P i)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact congrFun (ih (fun j=>E j.succ)) i
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
