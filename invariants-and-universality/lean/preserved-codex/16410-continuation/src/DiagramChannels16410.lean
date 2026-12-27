import InternalDouchaTopology16410
import CentralOmission16410

/-! Internal decoding of the frozen labeled diagrams. The index set is a
set of actual diagrams, so every operation and rational test is accessible
by a single first-order expression, uniformly in the index. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X} {f : X → M.obj}

def part (M : ZFCModel.{0}) (b : Bool) (p : M.obj) : M.obj := by
  classical
  exact if h : ∃ x y, p=M.ordered x y then
    if b then h.choose else h.choose_spec.choose
  else M.empty

theorem part_ok (M : ZFCModel.{0}) (b : Bool) (x y : M.obj) :
    part M b (M.ordered x y) = if b then x else y := by
  have h : ∃ a c, M.ordered x y = M.ordered a c := ⟨x,y,rfl⟩
  unfold part
  rw [dite_eq_left h]
  obtain ⟨u,v⟩ := ordered_inj (M := M) h.choose_spec.choose_spec
  cases b
  · exact v.symm
  · exact u.symm

theorem part_df (b : Bool) (a : DF C f) : DF C (fun x => part M b (f x)) := by
  apply DF.graph
  have w : DP (bindC C) (fun x =>
    (∃ i j, f x.1 = M.ordered i j ∧ x.2 = if b then i else j) ∨
    ((¬∃ i j, f x.1 = M.ordered i j) ∧ x.2=M.empty)) := by
    have a3 := a.up.up.up
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ev16410
  apply w.congr
  intro x
  constructor
  · rintro (⟨i,j,h,t⟩ | ⟨h,t⟩)
    · rw [h,part_ok,t]
    · unfold part; rw [dite_eq_right h,t]
  · intro t
    by_cases h : ∃ i j, f x.1=M.ordered i j
    · obtain ⟨i,j,p⟩ := h
      exact .inl ⟨i,j,p,by rw [t,p,part_ok]⟩
    · exact .inr ⟨h,by rw [t]; unfold part; rw [dite_eq_right h]⟩

def dom (M : ZFCModel.{0}) (p : M.obj) := part M true p
def op (M : ZFCModel.{0}) (p : M.obj) := part M true (part M false p)
def unit (M : ZFCModel.{0}) (p : M.obj) := part M true (part M false (part M false p))
def neg (M : ZFCModel.{0}) (p : M.obj) :=
  part M true (part M false (part M false (part M false p)))
def cut (M : ZFCModel.{0}) (p : M.obj) :=
  part M false (part M false (part M false (part M false p)))

theorem decode (G : GroupCode M) (d : M.obj) :
    let p := Diagram M G.carrier G.mul G.id G.inv d
    dom M p=G.carrier ∧ op M p=G.mul ∧ unit M p=G.id ∧ neg M p=G.inv ∧ cut M p=d := by
  simp [Diagram,dom,op,unit,neg,cut,part_ok]

theorem dom_df (a : DF C f) : DF C (fun x => dom M (f x)) := part_df true a
theorem op_df (a : DF C f) : DF C (fun x => op M (f x)) := part_df true (part_df false a)
theorem unit_df (a : DF C f) : DF C (fun x => unit M (f x)) :=
  part_df true (part_df false (part_df false a))
theorem neg_df (a : DF C f) : DF C (fun x => neg M (f x)) :=
  part_df true (part_df false (part_df false (part_df false a)))
theorem cut_df (a : DF C f) : DF C (fun x => cut M (f x)) :=
  part_df false (part_df false (part_df false (part_df false a)))

macro "stage16410" : tactic => `(tactic|
  with_reducible repeat first | apply dom_df | apply op_df | apply unit_df
                              | apply neg_df | apply cut_df | apply DP.finite | apply DP.bound
                              | apply DF.ev | apply DP.sub | apply DP.inj | assumption
                              | apply DP.mem | apply DP.eq | apply DP.atPair | apply DP.equi | apply DP.graph
                              | apply DP.product | apply DP.both | apply DP.either | apply DP.iff | apply DP.neg
                              | apply DP.imp | apply DP.some | apply DP.every | apply DF.here | apply DF.input
                              | apply DF.const | apply DF.ordered | apply DF.pair | apply DF.succ
                              | apply DF.here1 | apply DF.input1
                              | apply DF.here2 | apply DF.input2
                              | apply DF.here3 | apply DF.input3
                              | apply DF.here4 | apply DF.input4
                              | apply DF.here5 | apply DF.input5
                              | apply DF.here6 | apply DF.input6
                              | apply DF.here7 | apply DF.input7
                              | apply DF.here8 | apply DF.input8
                              | apply DF.here9 | apply DF.input9 | apply DF.up)

/-- A collection of diagrams from the public roster together with a
common internal bound on their carriers. -/
structure Family (M : ZFCModel.{0}) where
  I : M.obj
  A : M.obj
  bound : ∀ p, M.mem p I → M.sub (dom M p) A
  valid : ∀ p, M.mem p I → ∃ (G : GroupCode M) (s d : M.obj),
      p = Diagram M G.carrier G.mul G.id G.inv d ∧ BiMetric G s d

namespace Family
variable (D : Family M) {p : M.obj}

theorem unit_in (h : M.mem p D.I) : M.mem (unit M p) (dom M p) := by
  obtain ⟨G,_,d,rfl,_⟩ := D.valid p h
  rw [(decode G d).1,(decode G d).2.2.1]
  exact G.unit_mem

theorem decode_at (h : M.mem p D.I) : ∃ (G : GroupCode M) (s : M.obj),
    dom M p=G.carrier ∧ op M p=G.mul ∧ unit M p=G.id ∧ neg M p=G.inv ∧
    BiMetric G s (cut M p) := by
  obtain ⟨G,s,d,rfl,m⟩ := D.valid p h
  obtain ⟨a,b,c,e,t⟩ := decode G d
  exact ⟨G,s,a,b,c,e,t.symm ▸ m⟩

end Family
end IU16410.Stage
